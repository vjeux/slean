import RowsOfAFile.FileWritten
import RowsOfAFile.FileAny
import RowsOfAFile.Front

/-!
# A file, from its first byte to its last

`of_rows` of `write.rs`, `Form::open` and `has_its_arrays` of `read.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## As it's written -/

/-- `MAGIC`. -/
def MAGIC : Bytes := [83, 76, 69, 65, 78, 80, 75, 2]

/-- The head, as far as its identity: what kind of file it is, its flags, how long its front is, and the number of the slean that wrote it. (`HEAD` is 64, `IDENTITY_AT` 32.) -/
def putHead (kind flags : UInt8) (number front : Bytes) : Bytes := MAGIC ++ [kind, flags, 0, 0] ++ bytes 4 front.length ++ number

/-- The end of `of_rows`: the head, its identity (`hash` is BLAKE3), the front, the pieces one after the other; and `behind` whatever is written there later. -/
def putFile (hash : Bytes → Bytes) (kind flags : UInt8) (number front : Bytes) (packed : List Bytes) (behind : Bytes) : Bytes :=
  putHead kind flags number front ++ hash (putHead kind flags number front ++ front) ++ front ++ packed.flatten ++ behind

/-! ## As it's read -/

/-- Something of each table, from the first one on. -/
def allTables {α : Type} (f : Nat → Out α) : (n t : Nat) → Out (List α)
  | 0, _ => ok []
  | n + 1, t => do
    let a ← f t
    let l ← allTables f n (t + 1)
    ok (a :: l)

/-- `(0..n).any(|i| u32_at(begins, i) > u32_at(begins, i + 1))`: whether it doesn't hold. -/
def isRising : List Nat → Bool
  | x :: y :: l => x ≤ y && isRising (y :: l)
  | _ => true

/-- The loop over the modules in `has_its_arrays`: their constants follow each other, and there are no more than `consts` of them. A module is its 16 numbers (`module::ROW`), of which the fourth is its first constant and the next three
are how many it has on each level. -/
def modulesLoop (consts : Nat) : (last : Nat) → List (List Nat) → Out Nat
  | last, [] => ok last
  | last, m :: l => do
    let first ← idx m 3
    let a ← idx m 4
    let b ← idx m 5
    let c ← idx m 6
    -- (`checked_add`: past 32 bits there are no such constants)
    if first ≠ last ∨ first + a + b + c > consts then no else modulesLoop consts (first + a + b + c) l

/-- The numbers of a module: `module_word`. What's behind them in its row are two checksums. -/
def moduleRow (b : Bytes) : Out (List Nat) := mapAll (fun x => wordOf 4 x 0) ((List.range 16).map fun i => (b.drop (4 * i)).take 4)

/-- What's kept of an open file, beside the bytes that are read of it: the arrays of its front, as whoever wants one reads it there. -/
structure Known where
  rows : List PieceRow
  begins : List Nat
  tables : List Rows
  shapes : List Shape
  textBegins : List Nat
  levelBegins : List Nat
  valueBegins : List Nat
  constFirsts : List Nat
  codeFirsts : List Nat
  modules : List (List Nat)
  makers : Nat
  byName : List (Nat × Nat)

/-- `has_its_arrays`, of the array `Begins` of one table that has so many pieces. -/
def beginsRight (n : Nat) (begins : List Nat) : Bool := begins.length = (if n = 0 then 0 else n + 1) && isRising begins

/-- `Form::open`, from `Front::new` on: `front` are the bytes of the front, whose identity was right. -/
def openFront (file front : Bytes) : Out Known := do
  let slots ← frontNew front
  let rows ← slots.array front 1 0 >>= rowsOf 24 pieceRow
  let (begins, end_) ← beginsLoop 0 (64 + front.length) rows
  if end_ > file.length then no else do
  let runs ← allTables (fun t => slots.array front 0 t >>= rowsOf 12 runRow >>= runsLoop rows.length true 0) TABLES 0
  let _ ← eachOnce rows.length runs
  let tables ← allTables (fun t => idx runs t >>= newRows (rows.map PieceRow.unpacked)) TABLES 0
  let shapes ← slots.array front 6 8 >>= rowsOf 24 shapeRow
  let texts ← slots.array front 2 1 >>= rowsOf 4 wordRow
  let levels ← slots.array front 2 3 >>= rowsOf 4 wordRow
  let values ← slots.array front 2 8 >>= rowsOf 4 wordRow
  let _ ← when (beginsRight (tables.getD 1 noRows).pieces texts && beginsRight (tables.getD 3 noRows).pieces levels && beginsRight (tables.getD 8 noRows).pieces values)
  let consts ← slots.array front 5 12 >>= rowsOf 4 wordRow
  let codes ← slots.array front 5 13 >>= rowsOf 4 wordRow
  let _ ← when (consts.length = (tables.getD 12 noRows).pieces ∧ codes.length = (tables.getD 13 noRows).pieces)
  let modules ← slots.array front 3 0 >>= rowsOf 96 moduleRow
  let last ← modulesLoop (tables.getD 10 noRows).n 0 modules
  let _ ← when (last = (tables.getD 10 noRows).n)
  ok ⟨rows, begins, tables, shapes, texts, levels, values, consts, codes, modules, (slots 9 0).2, match slots.array front 4 0 >>= rowsOf 8 pairRow with
    | ok l => l
    | _ => []⟩

/-- `Form::open`: `file` is all of the file, `number` that of this slean. -/
def openFile (hash : Bytes → Bytes) (number file : Bytes) : Out Known := do
  let head ← get file 0 64
  if head.take 8 ≠ MAGIC then no else
  if (head.drop 16).take 16 ≠ number then no else do
  let length ← wordOf 4 head 3
  if 64 + length > file.length then no else do
  let front ← get file 64 length
  if hash (head.take 32 ++ front) ≠ head.drop 32 then no else openFront file front

/-- The open file: a piece is read when somebody asks for one, into a room of whatever was there before. -/
def Known.opened (k : Known) (hash : Bytes → Bytes) (file : Bytes) (room : Nat → Bytes) : Opened where
  tables := fun t => k.tables.getD t noRows
  bytes := fun c => do
    let p ← idx k.rows c
    let from_ ← beginOf k.begins k.rows c
    pieceOf hash file p from_ ((List.range (roomFor p).2).map fun i => (room c).getD i 0)
  begins := fun t => if t = 1 then k.textBegins else if t = 3 then k.levelBegins else k.valueBegins
  firsts := fun t => if t = 12 then k.constFirsts else k.codeFirsts
  shapes := k.shapes
  makers := k.makers
  modules := k.modules

/-- **What was read of a file at once is the file, as far as it goes:** `Own::hold` has read `held`, from the place `from_` on, and whoever finds a part there (`Own::read_whole_at`) has what lies in the file. -/
theorem held_is {file held : Bytes} {from_ length at_ n : Nat} {b : Bytes} (read : get file from_ length = ok held) (h : from_ ≤ at_) (e : get held (at_ - from_) n = ok b) : get file at_ n = ok b := by
  have whole : from_ + length ≤ file.length := by unfold get at read; split at read; assumption; cases read
  rw [get_of whole] at read
  cases read
  unfold get at e ⊢
  split at e
  · next le =>
    simp only [List.length_take, List.length_drop] at le
    rw [ite_eq_left (by omega)]
    rw [← e]
    congr 1
    rw [List.drop_take, List.drop_drop, List.take_take, show from_ + (at_ - from_) = at_ by omega, Nat.min_eq_left (by omega)]
  · cases e

/-! ## Whatever the bytes are -/

theorem allTables_ok {α : Type} {f : Nat → Out α} {P : Nat → α → Prop} (n t : Nat) (h : ∀ i, t ≤ i → i < t + n → Calm (f i) ∧ ∀ a, f i = ok a → P i a) :
    Calm (allTables f n t) ∧ ∀ l, allTables f n t = ok l → l.length = n ∧ ∀ (i : Nat) (a : α), l[i]? = some a → P (t + i) a := by
  induction n generalizing t with
  | zero => exact ⟨nofun, fun l e => by cases e; exact ⟨rfl, by simp⟩⟩
  | succ n ih =>
    obtain ⟨c1, k1⟩ := h t (Nat.le_refl _) (by omega)
    obtain ⟨c2, k2⟩ := ih (t + 1) fun i h1 h2 => h i (by omega) (by omega)
    rw [allTables]
    refine ⟨calm_then c1 fun _ _ => calm_then c2 fun _ _ => calm_ok _, fun l e => ?_⟩
    obtain ⟨a, e1, e⟩ := then_ok.mp e
    obtain ⟨l', e2, e⟩ := then_ok.mp e
    cases e
    obtain ⟨g1, g2⟩ := k2 l' e2
    refine ⟨by simp [g1], fun i x hx => ?_⟩
    cases i with
    | zero => simp at hx; subst hx; exact k1 _ e1
    | succ i =>
      have := g2 i x (by simpa using hx)
      rwa [show t + 1 + i = t + (i + 1) by omega] at this

theorem isRising_ok {l : List Nat} (h : isRising l = true) : ∀ (i x y : Nat), l[i]? = some x → l[i + 1]? = some y → x ≤ y := by
  induction l with
  | nil => intro i x y hx; simp at hx
  | cons a l ih =>
    cases l with
    | nil => intro i x y _ hy; simp at hy
    | cons b l =>
      simp only [isRising, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i x y hx hy
      cases i with
      | zero => simp at hx hy; omega
      | succ i => exact ih h.2 i x y (by simpa using hx) (by simpa using hy)

theorem modulesLoop_calm (consts last : Nat) (l : List (List Nat)) (h : ∀ m ∈ l, m.length = 16) : Calm (modulesLoop consts last l) := by
  induction l generalizing last with
  | nil => exact calm_ok _
  | cons m l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have e : ∀ i, i < 16 → ∃ v, idx m i = ok v := fun i hi => ⟨_, idx_is (List.getElem?_eq_getElem (by omega))⟩
    obtain ⟨a, ea⟩ := e 3 (by decide)
    obtain ⟨b, eb⟩ := e 4 (by decide)
    obtain ⟨c, ec⟩ := e 5 (by decide)
    obtain ⟨d, ed⟩ := e 6 (by decide)
    rw [modulesLoop, ea]
    simp only [ok_then]
    rw [eb]
    simp only [ok_then]
    rw [ec]
    simp only [ok_then]
    rw [ed]
    simp only [ok_then]
    split
    · exact calm_no
    · exact ih _ h2

theorem modulesLoop_right {consts last end_ : Nat} {l : List (List Nat)} (h : modulesLoop consts last l = ok end_) (small : consts < 2 ^ 32) (h16 : ∀ m ∈ l, m.length = 16) : ∀ m ∈ l, ModuleRight m := by
  induction l generalizing last with
  | nil => simp
  | cons m l ih =>
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.mp h16
    rw [modulesLoop] at h
    obtain ⟨a, ha, h⟩ := then_ok.mp h
    obtain ⟨b, hb, h⟩ := then_ok.mp h
    obtain ⟨c, hc, h⟩ := then_ok.mp h
    obtain ⟨d, hd, h⟩ := then_ok.mp h
    split at h
    · cases h
    · next le =>
      refine List.forall_mem_cons.mpr ⟨⟨g1, fun a' b' c' d' h1 h2 h3 h4 => ?_⟩, ih h g2⟩
      rw [idx_is h1] at ha; cases ha
      rw [idx_is h2] at hb; cases hb
      rw [idx_is h3] at hc; cases hc
      rw [idx_is h4] at hd; cases hd
      omega

theorem beginsLoop_calm (i at_ : Nat) (l : List PieceRow) : Calm (beginsLoop i at_ l) := by
  induction l generalizing i at_ with
  | nil => exact calm_ok _
  | cons p l ih =>
    rw [beginsLoop]
    split
    · exact calm_no
    · exact calm_then (ih _ _) fun _ _ => calm_ok _

theorem beginsLoop_right {i at_ : Nat} {l : List PieceRow} {r : List Nat × Nat} (h : beginsLoop i at_ l = ok r) : ∀ p ∈ l, p.length ≤ p.unpacked ∧ p.unpacked / 255 ≤ p.length := by
  induction l generalizing i at_ r with
  | nil => simp
  | cons p l ih =>
    rw [beginsLoop] at h
    split at h
    · cases h
    · obtain ⟨r', h1, _⟩ := then_ok.mp h
      exact List.forall_mem_cons.mpr ⟨by omega, ih h1⟩

/-- A step of `openFile`: it doesn't panic, and what comes of it is something. -/
theorem step_ok {α β : Type} {x : Out α} {g : α → Out β} {P : β → Prop} (c : Calm x) (k : ∀ a, x = ok a → Calm (g a) ∧ ∀ b, g a = ok b → P b) : Calm (x >>= g) ∧ ∀ b, (x >>= g) = ok b → P b := by
  refine ⟨calm_then c fun a ha => (k a ha).1, fun b hb => ?_⟩
  obtain ⟨a, h1, h2⟩ := then_ok.mp hb
  exact (k a h1).2 b h2

/-- What `openFile` knows of a file that it takes. -/
structure Known.Right (k : Known) (file : Bytes) : Prop where
  tables : k.tables.length = TABLES ∧ ∀ (t : Nat) (T : Rows), k.tables[t]? = some T → RowsRight k.rows.length (k.rows.map PieceRow.unpacked) T ∧ T.n < 2 ^ 32
  rows : ∀ p ∈ k.rows, p.unpacked < 2 ^ 32
  begins : ∃ start end_, beginsLoop 0 start k.rows = ok (k.begins, end_)
  shapes : ∀ s ∈ k.shapes, s.kinds.length = 16
  texts : beginsRight (k.tables.getD 1 noRows).pieces k.textBegins = true
  levels : beginsRight (k.tables.getD 3 noRows).pieces k.levelBegins = true
  values : beginsRight (k.tables.getD 8 noRows).pieces k.valueBegins = true
  words : (∀ x ∈ k.textBegins, x < 2 ^ 32) ∧ (∀ x ∈ k.levelBegins, x < 2 ^ 32) ∧ ∀ x ∈ k.valueBegins, x < 2 ^ 32
  consts : k.constFirsts.length = (k.tables.getD 12 noRows).pieces
  codes : k.codeFirsts.length = (k.tables.getD 13 noRows).pieces
  modules : ∀ m ∈ k.modules, ModuleRight m
  once : ∃ runs : List (List Run), eachOnce k.rows.length runs = ok () ∧ ∀ (t : Nat) (T : Rows), k.tables[t]? = some T → runs[t]? = some T.runs

theorem pieceRow_ok (x : Bytes) (h : x.length = 24) : Calm (pieceRow x) ∧ ∀ p, pieceRow x = ok p → p.unpacked < 2 ^ 32 := by
  obtain ⟨a, e1, -⟩ := wordOf_some (n := 4) (k := 0) (w := x) (by omega)
  obtain ⟨b, e2, l2⟩ := wordOf_some (n := 4) (k := 1) (w := x) (by omega)
  unfold pieceRow
  rw [e1, e2, cut_of (by omega)]
  exact ⟨nofun, fun p e => by cases e; simpa using l2⟩

theorem runRow_ok (x : Bytes) (h : x.length = 12) : Calm (runRow x) ∧ ∀ r, runRow x = ok r → r.row < 2 ^ 32 := by
  obtain ⟨a, e1, l1⟩ := wordOf_some (n := 4) (k := 0) (w := x) (by omega)
  obtain ⟨b, e2, -⟩ := wordOf_some (n := 4) (k := 1) (w := x) (by omega)
  obtain ⟨c, -, e3⟩ := byteAt_calm (b := x) (i := 8) (by omega)
  obtain ⟨d, -, e4⟩ := byteAt_calm (b := x) (i := 9) (by omega)
  unfold runRow
  rw [e1, e2, e3, e4]
  exact ⟨nofun, fun p e => by cases e; simpa using l1⟩

theorem shapeRow_ok (x : Bytes) (h : x.length = 24) : Calm (shapeRow x) ∧ ∀ s, shapeRow x = ok s → s.kinds.length = 16 := by
  obtain ⟨a, -, e1⟩ := byteAt_calm (b := x) (i := 0) (by omega)
  obtain ⟨b, -, e2⟩ := byteAt_calm (b := x) (i := 1) (by omega)
  obtain ⟨c, -, e3⟩ := byteAt_calm (b := x) (i := 6) (by omega)
  unfold shapeRow
  rw [e1, e2, e3, cut_of (by omega), cut_of (by omega), cut_of (by omega)]
  exact ⟨nofun, fun p e => by cases e; simp; omega⟩

theorem wordRow_ok (x : Bytes) (h : x.length = 4) : Calm (wordRow x) ∧ ∀ v, wordRow x = ok v → v < 2 ^ 32 := by
  obtain ⟨a, e1, l1⟩ := wordOf_some (n := 4) (k := 0) (w := x) (by omega)
  unfold wordRow
  rw [e1]
  exact ⟨nofun, fun _ e => by cases e; simpa using l1⟩

theorem moduleRow_ok (x : Bytes) (h : x.length = 96) : Calm (moduleRow x) ∧ ∀ m, moduleRow x = ok m → m.length = 16 := by
  have := mapAll_ok (f := fun x => wordOf 4 x 0) (P := fun _ => True) ((List.range 16).map fun i => (x.drop (4 * i)).take 4) fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi := List.mem_range.mp hi
    obtain ⟨a, e, -⟩ := wordOf_some (n := 4) (k := 0) (w := (x.drop (4 * i)).take 4) (by simp; omega)
    rw [e]
    exact ⟨nofun, fun _ _ => trivial⟩
  unfold moduleRow
  exact ⟨this.1, fun m e => by have := (this.2 m e).1; simpa using this⟩

/-- **Whatever the bytes of a file are, opening it never panics:** it's an error, or a file of which all that's checked holds. -/
theorem openFile_ok (hash : Bytes → Bytes) (number file : Bytes) : Calm (openFile hash number file) ∧ ∀ k, openFile hash number file = ok k → k.Right file := by
  unfold openFile
  refine step_ok (calm_get _ _ _) fun head h1 => ?_
  have l1 := (get_ok h1).2.2
  split
  · exact ⟨nofun, nofun⟩
  split
  · exact ⟨nofun, nofun⟩
  obtain ⟨length, e2, -⟩ := wordOf_some (n := 4) (k := 3) (w := head) (by omega)
  rw [e2]
  simp only [ok_then]
  split
  · exact ⟨nofun, nofun⟩
  refine step_ok (calm_get _ _ _) fun front h3 => ?_
  split
  · exact ⟨nofun, nofun⟩
  unfold openFront
  obtain ⟨c4, k4⟩ := frontNew_ok front
  refine step_ok c4 fun slots h4 => ?_
  have inside := k4 slots h4
  -- an array, and its rows
  have arr : ∀ {α : Type} {P : α → Prop} (what table n : Nat) (f : Bytes → Out α), what < 11 → (∀ x : Bytes, x.length = n → Calm (f x) ∧ ∀ a, f x = ok a → P a) →
      Calm (slots.array front what table >>= rowsOf n f) ∧ ∀ l, (slots.array front what table >>= rowsOf n f) = ok l → ∀ a ∈ l, P a := by
    intro α P what table n f hw hf
    obtain ⟨x, e, -⟩ := inside.array hw table
    rw [e]
    simp only [ok_then]
    obtain ⟨c, k⟩ := rowsOf_ok x hf
    exact ⟨c, fun l hl => (k l hl).2⟩
  obtain ⟨c5, k5⟩ := arr (P := fun p => p.unpacked < 2 ^ 32) 1 0 24 pieceRow (by decide) pieceRow_ok
  refine step_ok c5 fun rows h5 => ?_
  have r5 := k5 rows h5
  refine step_ok (beginsLoop_calm _ _ _) fun b6 h6 => ?_
  obtain ⟨begins, end_⟩ := b6
  simp only
  split
  · exact ⟨nofun, nofun⟩
  obtain ⟨c7, k7⟩ := allTables_ok (f := fun t => slots.array front 0 t >>= rowsOf 12 runRow >>= runsLoop rows.length true 0) (P := fun _ l => RunsRight rows.length l) TABLES 0 fun t _ _ => by
    obtain ⟨c, k⟩ := arr (P := fun r : RunRow => r.row < 2 ^ 32) 0 t 12 runRow (by decide) runRow_ok
    exact step_ok c fun rs hr => ⟨(runsLoop_ok (k rs hr) true 0).1, fun l hl => runsRight (k rs hr) hl⟩
  refine step_ok c7 fun runs h7 => ?_
  obtain ⟨n7, r7⟩ := k7 runs h7
  refine step_ok eachOnce_ok.1 fun u h8 => ?_
  have sizes : (rows.map PieceRow.unpacked).length = rows.length := by simp
  obtain ⟨c9, k9⟩ := allTables_ok (f := fun t => idx runs t >>= newRows (rows.map PieceRow.unpacked)) (P := fun t T => runs[t]? = some T.runs ∧ RowsRight rows.length (rows.map PieceRow.unpacked) T ∧ T.n < 2 ^ 32) TABLES 0 fun t _ ht => by
    have hq : runs[t]? = some runs[t] := List.getElem?_eq_getElem (by omega)
    rw [idx_is hq]
    simp only [ok_then]
    have right := r7 t _ hq
    obtain ⟨c, k⟩ := newRows_ok sizes right
    refine ⟨c, fun T hT => ?_⟩
    obtain ⟨t1, t2⟩ := k T hT
    refine ⟨by rw [t1]; exact hq, t2, ?_⟩
    rw [t2.n]
    split
    · decide
    · unfold lastRow
      cases g : T.runs.getLast? with
      | none => decide
      | some r => exact t2.right.small r (List.mem_of_getLast? g)
  refine step_ok c9 fun tables h9 => ?_
  obtain ⟨n9, r9⟩ := k9 tables h9
  obtain ⟨c10, k10⟩ := arr (P := fun s : Shape => s.kinds.length = 16) 6 8 24 shapeRow (by decide) shapeRow_ok
  refine step_ok c10 fun shapes h10 => ?_
  refine step_ok (arr 2 1 4 wordRow (by decide) wordRow_ok).1 fun texts g1 => ?_
  have g1 := (arr 2 1 4 wordRow (by decide) wordRow_ok).2 texts g1
  refine step_ok (arr 2 3 4 wordRow (by decide) wordRow_ok).1 fun levels g2 => ?_
  have g2 := (arr 2 3 4 wordRow (by decide) wordRow_ok).2 levels g2
  refine step_ok (arr 2 8 4 wordRow (by decide) wordRow_ok).1 fun values g3 => ?_
  have g3 := (arr 2 8 4 wordRow (by decide) wordRow_ok).2 values g3
  refine step_ok (calm_when _) fun _ h11 => ?_
  have h11 := when_ok.mp h11
  rw [Bool.and_eq_true, Bool.and_eq_true] at h11
  refine step_ok (arr 5 12 4 wordRow (by decide) wordRow_ok).1 fun consts _ => ?_
  refine step_ok (arr 5 13 4 wordRow (by decide) wordRow_ok).1 fun codes _ => ?_
  refine step_ok (calm_when _) fun _ h12 => ?_
  have h12 := when_ok.mp h12
  rw [decide_eq_true_eq] at h12
  obtain ⟨c13, k13⟩ := arr (P := fun m : List Nat => m.length = 16) 3 0 96 moduleRow (by decide) moduleRow_ok
  refine step_ok c13 fun modules h13 => ?_
  refine step_ok (modulesLoop_calm _ _ _ (k13 modules h13)) fun last h14 => ?_
  have top : (tables.getD 10 noRows).n < 2 ^ 32 := by
    have lt : 10 < tables.length := by rw [n9]; decide
    have hq : tables[10]? = some tables[10] := List.getElem?_eq_getElem lt
    rw [List.getD_eq_getElem?_getD, hq]
    exact (r9 10 _ hq).2.2
  refine step_ok (calm_when _) fun _ _ => ?_
  refine ⟨nofun, fun k hk => ?_⟩
  cases hk
  refine ⟨⟨n9, fun t T hT => ?_⟩, r5, ⟨_, _, h6⟩, k10 shapes h10, h11.1.1, h11.1.2, h11.2, ⟨g1, g2, g3⟩, h12.1, h12.2, modulesLoop_right h14 top (k13 modules h13), runs, by cases u; exact h8, fun t T hT => ?_⟩
  · have := r9 t T hT
    rw [Nat.zero_add] at this
    exact this.2
  · have := r9 t T hT
    rw [Nat.zero_add] at this
    exact this.1

theorem beginsRight_ok {n : Nat} {l : List Nat} (h : beginsRight n l = true) : l.length = (if n = 0 then 0 else n + 1) ∧ ∀ (i x y : Nat), l[i]? = some x → l[i + 1]? = some y → x ≤ y := by
  simp only [beginsRight, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, isRising_ok h.2⟩

/-- What `any_file_does_no_harm` asks for, every file has that's open. -/
theorem Known.checked {k : Known} {file : Bytes} (h : k.Right file) (hash : Bytes → Bytes) (room : Nat → Bytes) : (k.opened hash file room).Checked (k.rows.map PieceRow.unpacked) := by
  obtain ⟨n, tab⟩ := h.tables
  obtain ⟨start, end_, hb⟩ := h.begins
  have at_ : ∀ t, t < TABLES → ∃ T, k.tables[t]? = some T ∧ k.tables.getD t noRows = T := fun t ht => by
    have hq : k.tables[t]? = some k.tables[t] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, hq, by rw [List.getD_eq_getElem?_getD, hq]; rfl⟩
  refine ⟨fun t ht => ?_, fun c size hc => ?_, fun size hs => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, h.shapes, h.modules⟩
  · obtain ⟨T, h1, h2⟩ := at_ t ht
    show RowsRight _ _ (k.tables.getD t noRows) ∧ (k.tables.getD t noRows).n < 2 ^ 32
    rw [h2, List.length_map]
    exact tab t T h1
  · obtain ⟨p, hp, rfl⟩ : ∃ p, k.rows[c]? = some p ∧ p.unpacked = size := by
      rw [List.getElem?_map] at hc
      exact Option.map_eq_some_iff.mp hc
    show Calm (do
      let p ← idx k.rows c
      let from_ ← beginOf k.begins k.rows c
      pieceOf hash file p from_ ((List.range (roomFor p).2).map fun i => (room c).getD i 0)) ∧ ∀ b, (do
      let p ← idx k.rows c
      let from_ ← beginOf k.begins k.rows c
      pieceOf hash file p from_ ((List.range (roomFor p).2).map fun i => (room c).getD i 0)) = ok b → b.length = p.unpacked + 16
    rw [idx_is hp, beginOf_is (beginsLoop_right hb) hb (List.getElem?_eq_some_iff.mp hp).1]
    exact pieceOf_ok (by simp)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact h.rows p hp
  · show ((if t = 1 then k.textBegins else if t = 3 then k.levelBegins else k.valueBegins).length = _) ∧ _
    rcases ht with e | e | e <;> subst e
    · exact beginsRight_ok h.texts
    · exact beginsRight_ok h.levels
    · exact beginsRight_ok h.values
  · show ∀ x ∈ (if t = 1 then k.textBegins else if t = 3 then k.levelBegins else k.valueBegins), x < 2 ^ 32
    rcases ht with e | e | e <;> subst e
    · exact h.words.1
    · exact h.words.2.1
    · exact h.words.2.2
  · show (if t = 12 then k.constFirsts else k.codeFirsts).length = _
    rcases ht with e | e <;> subst e
    · exact h.consts
    · exact h.codes

/-- **Whatever a file is, whoever opens it and asks for a row of any table gets an error, or a row whose parts come before it; and never anything else.** -/
theorem any_bytes_do_no_harm (hash : Bytes → Bytes) (number file : Bytes) (room : Nat → Bytes) (j : Junk) (c : Checks) : Calm (openFile hash number file) ∧ ∀ k, openFile hash number file = ok k → ∀ t id, t < TABLES →
    Calm ((k.opened hash file room).ask j c t id) ∧ ∀ row, (k.opened hash file room).ask j c t id = ok row → row.Right id c := by
  obtain ⟨c1, k1⟩ := openFile_ok hash number file
  exact ⟨c1, fun k hk t id ht => any_file_does_no_harm (Known.checked (k1 k hk) hash room) j c ht id⟩

end RowsOfAFile

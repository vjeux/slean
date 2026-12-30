import RowsOfAFile.Exprs

/-!
# Names

`Source::names` of `write.rs`, `names` of `rows.rs`, and `Form::name` of `read.rs`.
-/

namespace RowsOfAFile

open Out

/-- A name's row (`NameView`): its prefix, and a string or a number; or a number from 2^64 on, whose digits are a string. -/
inductive Name where
  | anonymous
  | str (p s : Nat)
  | num (p n : Nat)
  | bigNum (p s : Nat)
deriving Repr, DecidableEq

/-! ## As they're written -/

/-- What's written of a row. (`name::ANONYMOUS` 0, `STR` 1, `NUM` 2, `BIG_NUM` 3.) -/
structure NameRow where
  what : Nat
  first : Said
  second : Said

/-- How the row `r` says its prefix `p`, where the last one before that had one had `last`. -/
def prefixSaid (r p last : Nat) : Said := if p = last then .here 0 else if 1 ≤ r - p ∧ r - p ≤ 0xFFFF then .here (r - p) else .far p
/-- How a row says its string, where `next` is the one behind the last one that was said. -/
def stringSaid (s next : Nat) : Said := if next = s then .here 0 else if 1 ≤ s ∧ s ≤ 0xFFFF then .here s else .far s

/-- One row, and what the next one goes by: `prefix_before` and `next_string`. -/
def nameRowOf (r last next : Nat) : Name → NameRow × Nat × Nat
  | .anonymous => (⟨0, .here 0, .here 0⟩, last, next)
  | .str p s => (⟨1, prefixSaid r p last, stringSaid s next⟩, p, s + 1)
  | .num p n => (⟨2, prefixSaid r p last, .plain n⟩, p, next)
  | .bigNum p s => (⟨3, prefixSaid r p last, stringSaid s next⟩, p, s + 1)

def nameRows : (r last next : Nat) → List Name → List NameRow
  | _, _, _, [] => []
  | r, last, next, n :: ns => (nameRowOf r last next n).1 :: nameRows (r + 1) (nameRowOf r last next n).2.1 (nameRowOf r last next n).2.2 ns

namespace NameRow

def gather (r : NameRow) : List Nat := r.first.gather ++ r.second.gather
def control (r : NameRow) : UInt8 := UInt8.ofNat (r.what ||| r.first.class_ <<< 2 ||| r.second.class_ <<< 4)
def put (all : List Nat) (r : NameRow) : Bytes := r.first.put all ++ r.second.put all

end NameRow

/-- `Source::names`. -/
def putNames (from_ : Nat) (ns : List Name) : Bytes :=
  let rows := nameRows from_ 0 0 ns
  let far := done (rows.map NameRow.gather).flatten
  putFar far LONG ++ rows.map NameRow.control ++ (rows.map (NameRow.put far)).flatten

/-! ## As they're read -/

/-- `Numbers::<8>::far`: the far numbers lie by themselves here. -/
def far64At (far : List Nat) (width w : Nat) : Option Nat × Nat :=
  let (k, w) := nextBytes w width
  (far[k]?, w)

/-- `Numbers::<8>::next`. -/
def next64 (far : List Nat) (width how w : Nat) : Option Nat × Nat :=
  if how = 3 then far64At far width w else
  let (v, w) := nextBytes w how
  (some v, w)

/-- `u32::try_from(x?).ok()?`. -/
def to32 (x : Option Nat) : Out Nat := do
  let x ← of x
  if x < 2 ^ 32 then ok x else no

/-- The prefix of the row `id`: the last one's, or a far number, or so many rows before. And what's left of the word. -/
def prefixOf (far : List Nat) (width how id last w : Nat) : Out (Nat × Nat) :=
  if how = 0 then ok (last, w)
  else if how = 3 then do
    let (x, w) := far64At far width w
    ok (← to32 x, w)
  else do
    let (v, w) := next64 far width how w
    let v ← of v
    let _ ← when (v % 2 ^ 32 ≤ id)
    ok (id - v % 2 ^ 32, w)

/-- The string: the one behind the last one's, or its number. -/
def stringOf (far : List Nat) (width how next w : Nat) : Out Nat := if how = 0 then ok next else to32 (next64 far width how w).1

/-- What a row says, whose control byte is `c` and whose numbers `w` begins with; and what the next one goes by. -/
def nameOf (far : List Nat) (width id c w last next : Nat) : Out (Name × Nat × Nat) :=
  let what := c &&& 3
  let how := c >>> 2 &&& 3
  if what = 0 then (if c = 0 then ok (.anonymous, last, next) else no) else do
  let (p, w) ← prefixOf far width how id last w
  if what = 2 then do
    let n ← of (next64 far width (c >>> 4) w).1
    ok (.num p n, p, next)
  else do
    let s ← stringOf far width (c >>> 4) next w
    ok (if what = 1 then .str p s else .bigNum p s, p, (s + 1) % 2 ^ 32)

/-- `large`: the word of 8 bytes from which on the large numbers are. -/
def nameLarge (rows : Nat) : Nat := rows + (rows + 7) / 8

/-- `names::size`. -/
def nameSize (b : Bytes) (rows : Nat) : Out Nat := do
  let (n, _) ← readCount b 0
  ok (8 * (nameLarge rows + rows + n))

/-- A row as it's kept: its prefix, its string or its number, or which of the large numbers that is; and what it is. -/
def storeRow (known : Bytes) (rows i p component what : Nat) : Out Bytes := do
  let known ← set known (4 * (2 * i)) (bytes 4 p)
  let known ← set known (4 * (2 * i + 1)) (bytes 4 component)
  set known (8 * rows + i) [UInt8.ofNat what]

/-- What's kept of the row `i`, and how many large numbers there are then. (`LARGE` is 4.) -/
def storeName (known : Bytes) (rows i large : Nat) : Name → Out (Bytes × Nat)
  | .anonymous => do ok (← storeRow known rows i 0 0 0, large)
  | .str p s => do ok (← storeRow known rows i p s 1, large)
  | .bigNum p s => do ok (← storeRow known rows i p s 3, large)
  | .num p n =>
    if n < 2 ^ 32 then do ok (← storeRow known rows i p n 2, large) else do
    let known ← set known (8 * (nameLarge rows + large)) (bytes 8 n)
    ok (← storeRow known rows i p large 4, large + 1)

/-- The loop in `names::work`, from the row `i` on, whose numbers are at `p`. `first` is the table's row that's the piece's first one. -/
def nameLoop (b : Bytes) (far : List Nat) (width first rows : Nat) : (i : Nat) → (controls : Bytes) → (p last next large : Nat) → (known : Bytes) → Out (Nat × Nat × Bytes)
  | _, [], p, _, _, large, known => ok (p, large, known)
  | i, c :: controls, p, last, next, large, known => do
    let c := c.toNat
    if c >>> 4 > 3 then no else
    let word ← le <$> get b p 8
    let (name, last, next) ← nameOf far width (first + i) c word last next
    let (known, large) ← storeName known rows i large name
    nameLoop b far width first rows (i + 1) controls (p + long4 width (c >>> 2 &&& 3) + long4 width (c >>> 4)) last next large known

/-- `names::work`: what it wrote. -/
def nameWork (b : Bytes) (first rows : Nat) (to : Bytes) : Out Bytes := do
  let (n, p) ← readCount b 0
  -- (`to.split_at_mut(8 * (large(rows) + rows))`, and the far numbers in the second half)
  if to.length < 8 * (nameLarge rows + rows) + 8 * n then panics else
  let (far, p) ← far64 b p n
  let controls ← own b p rows
  let (p, large, known) ← nameLoop b far (width n) first rows 0 controls (p + rows) 0 0 0 (to.take (8 * (nameLarge rows + rows)))
  if p + SPARE = b.length then ok (known.take (8 * (nameLarge rows + large))) else no

/-- `names::row`. -/
def nameAt (w : Bytes) (rows i : Nat) : Out Name := do
  let word ← wordOf 8 w i
  let p := word % 2 ^ 32
  let component := word >>> 32
  let what ← byteAt w (8 * rows + i)
  if what = 1 then ok (.str p component)
  else if what = 2 then ok (.num p component)
  else if what = 3 then ok (.bigNum p component)
  else if what = 4 then do ok (.num p (← wordOf 8 w (nameLarge rows + component)))
  else ok .anonymous

/-- `Form::name`: a name is asked for by its number `id`. The first one is the anonymous name, and no other is; and a prefix comes before its name. -/
def nameRight (id : Nat) (n : Name) : Out Name :=
  match n with
  | .anonymous => if id = 0 then ok n else no
  | .str p _ | .num p _ | .bigNum p _ => if p < id then ok n else no

/-! ## What's kept is what was read -/

/-- What's kept of the row `i`, where there are `large` large numbers. -/
def Keeps (w : Bytes) (rows i large : Nat) (n : Name) : Prop :=
  ∃ p component what, Stands w (8 * i) (bytes 4 p ++ bytes 4 component) ∧ Stands w (8 * rows + i) [UInt8.ofNat what] ∧ p < 2 ^ 32 ∧ component < 2 ^ 32 ∧
    match n with
    | .anonymous => what = 0
    | .str q s => p = q ∧ component = s ∧ what = 1
    | .bigNum q s => p = q ∧ component = s ∧ what = 3
    | .num q k => p = q ∧ ((component = k ∧ what = 2) ∨ (what = 4 ∧ component < large ∧ k < 2 ^ 64 ∧ Stands w (8 * (nameLarge rows + component)) (bytes 8 k)))

theorem Keeps.read {w : Bytes} {rows i large : Nat} {n : Name} (h : Keeps w rows i large n) : nameAt w rows i = ok n := by
  obtain ⟨p, component, what, h1, h2, h3, h4, h5⟩ := h
  have word : wordOf 8 w i = ok (p + 2 ^ 32 * component) := by
    have c := h1.cut
    simp only [List.length_append, length_bytes, Nat.reduceAdd] at c
    rw [wordOf, c, map_ok, le_append, le_bytes_of_lt (by simpa using h3), le_bytes_of_lt (by simpa using h4), length_bytes]
  have byte : w[8 * rows + i]? = some (UInt8.ofNat what) := by
    have := (stands_iff.mp h2).2 0 (by simp)
    simpa using this
  have e1 : (p + 2 ^ 32 * component) % 2 ^ 32 = p := by omega
  have e2 : (p + 2 ^ 32 * component) >>> 32 = component := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold nameAt
  rw [word, byteAt_is byte]
  simp only [ok_then, e1, e2]
  cases n with
  | anonymous => subst h5; rfl
  | str q s => obtain ⟨rfl, rfl, rfl⟩ := h5; rfl
  | bigNum q s => obtain ⟨rfl, rfl, rfl⟩ := h5; rfl
  | num q k =>
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, _, h6, h7⟩⟩ := h5
    · rfl
    · have := h7.wordOf (by simpa using h6)
      show (do ok (Name.num p (← wordOf 8 w (nameLarge rows + component)))) = _
      rw [this]; rfl

/-- What's written elsewhere leaves it as it is. -/
theorem Keeps.same {w v : Bytes} {rows i large more : Nat} {n : Name} (h : Keeps w rows i large n) (hl : large ≤ more)
    (s : ∀ q y, (q = 8 * i ∧ y.length = 8) ∨ (q = 8 * rows + i ∧ y.length = 1) ∨ (∃ k, k < large ∧ q = 8 * (nameLarge rows + k) ∧ y.length = 8) → Stands w q y → Stands v q y) : Keeps v rows i more n := by
  obtain ⟨p, component, what, h1, h2, h3, h4, h5⟩ := h
  refine ⟨p, component, what, s _ _ (.inl ⟨rfl, by simp⟩) h1, s _ _ (.inr (.inl ⟨rfl, rfl⟩)) h2, h3, h4, ?_⟩
  cases n with
  | num q k =>
    obtain ⟨rfl, h5 | ⟨h5, h6, h7, h8⟩⟩ := h5
    · exact ⟨rfl, .inl h5⟩
    · exact ⟨rfl, .inr ⟨h5, by omega, h7, s _ _ (.inr (.inr ⟨component, h6, rfl, by simp⟩)) h8⟩⟩
  | _ => exact h5

/-- What a row can say at most. -/
def Name.Small : Name → Prop
  | .anonymous => True
  | .str p s | .bigNum p s => p < 2 ^ 32 ∧ s < 2 ^ 32
  | .num p n => p < 2 ^ 32 ∧ n < 2 ^ 64

theorem storeRow_is {known : Bytes} {rows i p component what : Nat} (hi : i < rows) (hk : 8 * (nameLarge rows + rows) ≤ known.length) :
    ∃ w, storeRow known rows i p component what = ok w ∧ w.length = known.length ∧ Stands w (8 * i) (bytes 4 p ++ bytes 4 component) ∧ Stands w (8 * rows + i) [UInt8.ofNat what] ∧
      ∀ q y, (q + y.length ≤ 8 * i ∨ 8 * i + 8 ≤ q) → (q + y.length ≤ 8 * rows + i ∨ 8 * rows + i + 1 ≤ q) → Stands known q y → Stands w q y := by
  have lk : 9 * rows ≤ known.length := by unfold nameLarge at hk; omega
  obtain ⟨w1, e1, l1, s1, o1⟩ := set_is (to := known) (p := 4 * (2 * i)) (x := bytes 4 p) (by simp; omega)
  obtain ⟨w2, e2, l2, s2, o2⟩ := set_is (to := w1) (p := 4 * (2 * i + 1)) (x := bytes 4 component) (by simp; omega)
  obtain ⟨w3, e3, l3, s3, o3⟩ := set_is (to := w2) (p := 8 * rows + i) (x := [UInt8.ofNat what]) (by simp; omega)
  simp only [length_bytes, List.length_singleton] at o1 o2 o3
  refine ⟨w3, by simp only [storeRow, e1, e2, e3, ok_then], by omega, ?_, s3, fun q y h1 h2 st => o3 q y (by omega) (o2 q y (by omega) (o1 q y (by omega) st))⟩
  have a := o3 _ _ (by simp; omega) (o2 _ _ (by simp; omega) s1)
  have b := o3 _ _ (by simp; omega) s2
  obtain ⟨a1, a2⟩ := stands_iff.mp a
  obtain ⟨b1, b2⟩ := stands_iff.mp b
  simp only [length_bytes] at a1 a2 b1 b2
  refine stands_iff.mpr ⟨by simp; omega, fun j hj => ?_⟩
  simp only [List.length_append, length_bytes] at hj
  by_cases c : j < 4
  · rw [List.getElem?_append_left (by simpa using c), ← a2 j c]; congr 1; omega
  · rw [List.getElem?_append_right (by simp; omega), length_bytes, ← b2 (j - 4) (by omega)]; congr 1; omega

/-- **What's stored of a row is what's read of it,** and nothing that was there before is touched. -/
theorem storeName_is {known : Bytes} {rows i large : Nat} {n : Name} (hi : i < rows) (hr : rows ≤ 2 ^ 32) (hl : large ≤ i) (hk : known.length = 8 * (nameLarge rows + rows)) (small : n.Small) :
    ∃ w more, storeName known rows i large n = ok (w, more) ∧ w.length = known.length ∧ large ≤ more ∧ more ≤ large + 1 ∧ Keeps w rows i more n ∧
      ∀ j m, j < i → Keeps known rows j large m → Keeps w rows j more m := by
  have ll : 8 * rows + rows ≤ 8 * nameLarge rows := by unfold nameLarge; omega
  -- a row that says all by itself
  have plain : ∀ p component what, p < 2 ^ 32 → component < 2 ^ 32 → (∀ w, Stands w (8 * i) (bytes 4 p ++ bytes 4 component) → Stands w (8 * rows + i) [UInt8.ofNat what] → Keeps w rows i large n) →
      ∃ w more, (do ok (← storeRow known rows i p component what, large)) = ok (w, more) ∧ w.length = known.length ∧ large ≤ more ∧ more ≤ large + 1 ∧ Keeps w rows i more n ∧ ∀ j m, j < i → Keeps known rows j large m → Keeps w rows j more m := by
    intro p component what _ _ keeps
    obtain ⟨w, e, l, s1, s2, o⟩ := storeRow_is (p := p) (component := component) (what := what) hi (Nat.le_of_eq hk.symm)
    refine ⟨w, large, by rw [e]; rfl, l, Nat.le_refl _, by omega, keeps w s1 s2, fun j m hj h => h.same (Nat.le_refl _) fun q y hq st => ?_⟩
    rcases hq with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨k, hk', rfl, hy⟩
    · exact o _ _ (by omega) (by omega) st
    · exact o _ _ (by omega) (by omega) st
    · exact o _ _ (by omega) (by omega) st
  cases n with
  | anonymous => exact plain 0 0 0 (by decide) (by decide) fun w s1 s2 => ⟨0, 0, 0, s1, s2, by decide, by decide, rfl⟩
  | str p s => exact plain p s 1 small.1 small.2 fun w s1 s2 => ⟨p, s, 1, s1, s2, small.1, small.2, rfl, rfl, rfl⟩
  | bigNum p s => exact plain p s 3 small.1 small.2 fun w s1 s2 => ⟨p, s, 3, s1, s2, small.1, small.2, rfl, rfl, rfl⟩
  | num p n =>
    by_cases lt : n < 2 ^ 32
    · have := plain p n 2 small.1 lt fun w s1 s2 => ⟨p, n, 2, s1, s2, small.1, lt, rfl, .inl ⟨rfl, rfl⟩⟩
      simpa only [storeName, lt, ↓reduceIte] using this
    · obtain ⟨w1, e1, l1, s1, o1⟩ := set_is (to := known) (p := 8 * (nameLarge rows + large)) (x := bytes 8 n) (by simp; omega)
      obtain ⟨w, e, l, s2, s3, o⟩ := storeRow_is (known := w1) (p := p) (component := large) (what := 4) hi (by omega)
      simp only [length_bytes] at o1
      refine ⟨w, large + 1, by simp only [storeName, lt, ↓reduceIte, e1, e, ok_then], by omega, by omega, Nat.le_refl _, ?_, fun j m hj h => h.same (Nat.le_succ _) fun q y hq st => ?_⟩
      · exact ⟨p, large, 4, s2, s3, small.1, by omega, rfl, .inr ⟨rfl, by omega, small.2, o _ _ (by simp only [length_bytes]; omega) (by simp only [length_bytes]; omega) s1⟩⟩
      · rcases hq with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨k, hk', rfl, hy⟩
        · exact o _ _ (by omega) (by omega) (o1 _ _ (by omega) st)
        · exact o _ _ (by omega) (by omega) (o1 _ _ (by omega) st)
        · exact o _ _ (by omega) (by omega) (o1 _ _ (by omega) st)

/-! ## The loop -/

/-- The names, as they're read one after the other, without what's written. -/
def parseNames (b : Bytes) (far : List Nat) (width first : Nat) : (i : Nat) → (controls : Bytes) → (p last next : Nat) → Out (List Name × Nat)
  | _, [], p, _, _ => ok ([], p)
  | i, c :: controls, p, last, next => do
    let c := c.toNat
    if c >>> 4 > 3 then no else
    let word ← le <$> get b p 8
    let (name, last, next) ← nameOf far width (first + i) c word last next
    let (names, p) ← parseNames b far width first (i + 1) controls (p + long4 width (c >>> 2 &&& 3) + long4 width (c >>> 4)) last next
    ok (name :: names, p)

theorem nextBytes_lt {w n : Nat} : (nextBytes w n).1 < 2 ^ 24 := by
  have : lowest n ≤ 0xFFFFFF := by
    unfold lowest
    have h : n &&& 3 ≤ 3 := Nat.and_le_right
    generalize n &&& 3 = k at *
    match k, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  have := Nat.le_trans (Nat.and_le_right (n := w) (m := lowest n)) this
  simp only [nextBytes]; omega

theorem next64_lt {far : List Nat} {width how w v : Nat} (hf : ∀ x ∈ far, x < 2 ^ 64) (h : (next64 far width how w).1 = some v) : v < 2 ^ 64 := by
  unfold next64 at h
  split at h
  · exact hf v (List.mem_of_getElem? h)
  · have := nextBytes_lt (w := w) (n := how)
    simp only [Option.some.injEq] at h
    omega

theorem to32_ok {x : Option Nat} : Calm (to32 x) ∧ ∀ v, to32 x = ok v → x = some v ∧ v < 2 ^ 32 := by
  unfold to32
  cases x with
  | none => exact ⟨nofun, nofun⟩
  | some x =>
    simp only [of_some, ok_then]
    split
    · next h => exact ⟨nofun, fun v e => by cases e; exact ⟨rfl, h⟩⟩
    · exact ⟨nofun, nofun⟩

theorem prefixOf_ok {far : List Nat} {width how id last w : Nat} (hl : last < 2 ^ 32) (hi : id < 2 ^ 32) : Calm (prefixOf far width how id last w) ∧ ∀ p w', prefixOf far width how id last w = ok (p, w') → p < 2 ^ 32 := by
  unfold prefixOf
  split
  · exact ⟨nofun, fun p w' h => by cases h; exact hl⟩
  · split
    · refine ⟨calm_then to32_ok.1 fun _ _ => calm_ok _, fun p w' h => ?_⟩
      obtain ⟨x, h1, h⟩ := then_ok.mp h
      cases h
      exact (to32_ok.2 _ h1).2
    · refine ⟨calm_then (calm_of _) fun _ _ => calm_then (calm_when _) fun _ _ => calm_ok _, fun p w' h => ?_⟩
      obtain ⟨x, h1, h⟩ := then_ok.mp h
      obtain ⟨_, _, h⟩ := then_ok.mp h
      cases h; omega

theorem nameOf_ok {far : List Nat} {width id c w last next : Nat} (hf : ∀ x ∈ far, x < 2 ^ 64) (hl : last < 2 ^ 32) (hn : next < 2 ^ 32) (hi : id < 2 ^ 32) :
    Calm (nameOf far width id c w last next) ∧ ∀ n l m, nameOf far width id c w last next = ok (n, l, m) → n.Small ∧ l < 2 ^ 32 ∧ m < 2 ^ 32 := by
  obtain ⟨c1, k1⟩ := prefixOf_ok (far := far) (width := width) (how := c >>> 2 &&& 3) (w := w) hl hi
  unfold nameOf
  simp only
  split
  · split
    · exact ⟨nofun, fun n l m h => by cases h; exact ⟨trivial, hl, hn⟩⟩
    · exact ⟨nofun, nofun⟩
  · constructor
    · refine calm_then c1 fun _ _ => ?_
      split
      · exact calm_then (calm_of _) fun _ _ => calm_ok _
      · refine calm_then ?_ fun _ _ => calm_ok _
        unfold stringOf
        split
        · exact calm_ok _
        · exact to32_ok.1
    · intro n l m h
      obtain ⟨⟨p, w'⟩, h1, h⟩ := then_ok.mp h
      have hp := k1 _ _ h1
      simp only at h
      split at h
      · obtain ⟨x, h2, h⟩ := then_ok.mp h
        cases h
        refine ⟨⟨hp, ?_⟩, hp, hn⟩
        cases g : (next64 far width (c >>> 4) w').1 with
        | none => rw [g] at h2; cases h2
        | some y => rw [g] at h2; cases h2; exact next64_lt hf g
      · obtain ⟨x, h2, h⟩ := then_ok.mp h
        have hx : x < 2 ^ 32 := by
          unfold stringOf at h2
          split at h2
          · cases h2; exact hn
          · exact (to32_ok.2 _ h2).2
        cases h
        refine ⟨?_, hp, Nat.mod_lt _ (by decide)⟩
        split <;> exact ⟨hp, hx⟩

/-- **The loop keeps the names that are read,** or finds that there's no such piece. -/
theorem nameLoop_is {b : Bytes} {far : List Nat} {width first rows i p last next large : Nat} {controls known : Bytes} (hf : ∀ x ∈ far, x < 2 ^ 64) (hi : i + controls.length = rows) (hr : first + rows ≤ 2 ^ 32)
    (hl : large ≤ i) (hk : known.length = 8 * (nameLarge rows + rows)) (h1 : last < 2 ^ 32) (h2 : next < 2 ^ 32) :
    Calm (parseNames b far width first i controls p last next) ∧ (parseNames b far width first i controls p last next = no → nameLoop b far width first rows i controls p last next large known = no) ∧
      ∀ ns q, parseNames b far width first i controls p last next = ok (ns, q) → ∃ more w, nameLoop b far width first rows i controls p last next large known = ok (q, more, w) ∧ ns.length = controls.length ∧ large ≤ more ∧ more ≤ rows ∧
        w.length = known.length ∧ (∀ j n, ns[j]? = some n → Keeps w rows (i + j) more n) ∧ ∀ j n, j < i → Keeps known rows j large n → Keeps w rows j more n := by
  induction controls generalizing i p last next large known with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hi
    refine ⟨nofun, nofun, fun ns q h => ?_⟩
    cases h
    exact ⟨large, known, rfl, rfl, Nat.le_refl _, by omega, rfl, by simp, fun _ _ _ h => h⟩
  | cons c controls ih =>
    simp only [List.length_cons] at hi
    rw [parseNames, nameLoop]
    simp only
    split
    · exact ⟨nofun, fun _ => rfl, nofun⟩
    · cases g : get b p 8 with
      | no => exact ⟨nofun, fun _ => rfl, nofun⟩
      | panics => exact absurd g (calm_get _ _ _)
      | ok word =>
        simp only [map_ok, ok_then]
        obtain ⟨c1, k1⟩ := nameOf_ok (far := far) (width := width) (id := first + i) (c := c.toNat) (w := le word) hf h1 h2 (by omega)
        cases h : nameOf far width (first + i) c.toNat (le word) last next with
        | no => exact ⟨nofun, fun _ => rfl, nofun⟩
        | panics => exact absurd h c1
        | ok r =>
          obtain ⟨n, l, m⟩ := r
          obtain ⟨small, l2, m2⟩ := k1 _ _ _ h
          simp only [ok_then]
          obtain ⟨w, more, e1, e2, e3, e4, e5, e6⟩ := storeName_is (known := known) (rows := rows) (i := i) (large := large) (n := n) (by omega) (by omega) hl hk small
          rw [e1]
          simp only [ok_then]
          obtain ⟨c2, no2, yes2⟩ := ih (i := i + 1) (p := p + long4 width (c.toNat >>> 2 &&& 3) + long4 width (c.toNat >>> 4)) (last := l) (next := m) (large := more) (known := w) (by omega) (by omega) (by omega) l2 m2
          refine ⟨calm_then c2 fun _ _ => calm_ok _, fun hno => no2 ?_, fun ns q hok => ?_⟩
          · cases r : parseNames b far width first (i + 1) controls (p + long4 width (c.toNat >>> 2 &&& 3) + long4 width (c.toNat >>> 4)) l m with
            | no => rfl
            | ok r' => rw [r] at hno; cases hno
            | panics => rw [r] at hno; cases hno
          · obtain ⟨⟨ns', q'⟩, r1, hok⟩ := then_ok.mp hok
            cases hok
            obtain ⟨more', w', f1, f2, f3, f4, f5, f6, f7⟩ := yes2 _ _ r1
            refine ⟨more', w', f1, by simp [f2], by omega, f4, by omega, fun j n' hj => ?_, fun j n' hj h => f7 j n' (by omega) (e6 j n' hj h)⟩
            cases j with
            | zero => simp at hj; subst hj; exact f7 i n (by omega) e5
            | succ j =>
              have := f6 j n' (by simpa using hj)
              rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-! ## The two theorems -/

theorem Stands.of_own' {b x : Bytes} {p n : Nat} (h : RowsOfAFile.own b p n = ok x) : Stands b p x := by
  obtain ⟨h1, h2, h3⟩ := own_ok h
  rw [h2]
  exact ⟨b.take p, (b.drop p).drop n, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop], by simp; omega⟩

/-- **What `names::work` comes to,** whatever the bytes are: a piece whose rows are the names that are read one after the other, or none. -/
theorem nameWork_is {b to : Bytes} {first rows n p : Nat} (h1 : readCount b 0 = ok (n, p)) (hs : to.length = 8 * (nameLarge rows + rows + n)) (hr : first + rows ≤ 2 ^ 32) :
    (nameWork b first rows to = no ∧ ∀ far q cs ns e, far64 b p n = ok (far, q) → own b q rows = ok cs → parseNames b far (width n) first 0 cs (q + rows) 0 0 = ok (ns, e) → e + 16 ≠ b.length) ∨
    ∃ w far q cs ns e, nameWork b first rows to = ok w ∧ far64 b p n = ok (far, q) ∧ own b q rows = ok cs ∧ parseNames b far (width n) first 0 cs (q + rows) 0 0 = ok (ns, e) ∧ e + 16 = b.length ∧
      ns.length = rows ∧ ∀ i m, ns[i]? = some m → nameAt w rows i = ok m := by
  unfold nameWork
  rw [h1]
  simp only [ok_then]
  rw [ite_eq_right (by omega)]
  obtain ⟨calm, k⟩ := far64_ok b p n
  cases hf : far64 b p n with
  | no => exact .inl ⟨rfl, nofun⟩
  | panics => exact absurd hf calm
  | ok r =>
    obtain ⟨far, q⟩ := r
    obtain ⟨len, lt, _⟩ := k far q hf
    simp only [ok_then]
    cases ho : own b q rows with
    | no => exact .inl ⟨rfl, fun _ _ _ _ _ e1 e2 => by cases e1; rw [ho] at e2; cases e2⟩
    | panics => exact absurd ho (own_calm _ _ _)
    | ok cs =>
      have lc := (own_ok ho).2.2
      simp only [ok_then]
      have lk : (to.take (8 * (nameLarge rows + rows))).length = 8 * (nameLarge rows + rows) := by simp; omega
      obtain ⟨c, no_, yes⟩ := nameLoop_is (b := b) (far := far) (width := width n) (first := first) (rows := rows) (i := 0) (p := q + rows) (last := 0) (next := 0) (large := 0) (controls := cs) (known := to.take (8 * (nameLarge rows + rows)))
        lt (by omega) hr (Nat.le_refl _) lk (by decide) (by decide)
      cases hp : parseNames b far (width n) first 0 cs (q + rows) 0 0 with
      | panics => exact absurd hp c
      | no =>
        rw [no_ hp]
        exact .inl ⟨rfl, fun _ _ _ _ _ e1 e2 e3 => by cases e1; rw [ho] at e2; cases e2; rw [hp] at e3; cases e3⟩
      | ok r =>
        obtain ⟨ns, e⟩ := r
        obtain ⟨large, w, g1, g2, g3, g4, g5, g6, -⟩ := yes _ _ hp
        rw [g1]
        simp only [ok_then]
        split
        · next ends =>
          refine .inr ⟨_, far, q, cs, ns, e, rfl, rfl, ho, hp, ends, by omega, fun i m hm => ?_⟩
          have hi : i < rows := by have := (List.getElem?_eq_some_iff.mp hm).1; omega
          have := g6 i m hm
          rw [Nat.zero_add] at this
          refine Keeps.read (this.same (Nat.le_refl _) fun x y hx st => st.take ?_)
          have : 8 * rows + rows ≤ 8 * nameLarge rows := by unfold nameLarge; omega
          rcases hx with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨k, hk, rfl, hy⟩ <;> omega
        · next ends => exact .inl ⟨rfl, fun _ _ _ _ _ e1 e2 e3 => by cases e1; rw [ho] at e2; cases e2; rw [hp] at e3; cases e3; exact ends⟩

/-- **Whatever the bytes of a piece of names are,** it's none, or each of its rows is a name; and never a panic. -/
theorem names_ok {b to : Bytes} {first rows : Nat} (hs : nameSize b rows = ok to.length) (hr : first + rows ≤ 2 ^ 32) :
    Calm (nameWork b first rows to) ∧ ∀ w, nameWork b first rows to = ok w → ∀ i, i < rows → ∃ n, nameAt w rows i = ok n := by
  obtain ⟨⟨n, p⟩, h1, h2⟩ := then_ok.mp hs
  have size := Out.ok.inj h2
  rcases nameWork_is h1 size.symm hr with ⟨e, -⟩ | ⟨w, far, q, cs, ns, _, e, -, -, -, -, len, at_⟩
  · rw [e]; exact ⟨nofun, nofun⟩
  · rw [e]
    refine ⟨nofun, fun w' h i hi => ?_⟩
    cases h
    exact ⟨_, at_ i ns[i] (List.getElem?_eq_getElem (by omega))⟩

/-- What a name that's asked for says: its prefix comes before it. -/
theorem nameRight_ok {id : Nat} {n m : Name} (h : nameRight id n = ok m) : m = n ∧ (n = .anonymous → id = 0) ∧ ∀ p k, (n = .str p k ∨ n = .num p k ∨ n = .bigNum p k) → p < id := by
  cases n with
  | anonymous => simp only [nameRight] at h; split at h; cases h; exact ⟨rfl, fun _ => by assumption, fun p k e => by rcases e with e | e | e <;> cases e⟩; cases h
  | str q k => simp only [nameRight] at h; split at h; cases h; exact ⟨rfl, nofun, fun p k e => by rcases e with e | e | e <;> cases e; assumption⟩; cases h
  | num q k => simp only [nameRight] at h; split at h; cases h; exact ⟨rfl, nofun, fun p k e => by rcases e with e | e | e <;> cases e; assumption⟩; cases h
  | bigNum q k => simp only [nameRight] at h; split at h; cases h; exact ⟨rfl, nofun, fun p k e => by rcases e with e | e | e <;> cases e; assumption⟩; cases h

/-- What the row `r` can be: only the first one is the anonymous name, a prefix comes before its name, and there are no 2^32 - 1 strings. -/
def Name.Fits (r : Nat) : Name → Prop
  | .anonymous => r = 0
  | .str p s | .bigNum p s => p < r ∧ s + 1 < 2 ^ 32
  | .num p n => p < r ∧ n < 2 ^ 64

theorem far64At_is {all : List Nat} {v w : Nat} {y : Bytes} (h : v ∈ all) (l : all.length ≤ 2 ^ 24) (b : Begins w (bytes (width all.length) (place all v) ++ y)) :
    (far64At all (width all.length) w).1 = some v ∧ Begins (far64At all (width all.length) w).2 y := by
  obtain ⟨h1, h2⟩ := nextBytes_of b (width_is _).2.1 (length_bytes _ _)
  rw [le_bytes_of_lt (place_lt h l)] at h1
  refine ⟨?_, h2⟩
  simp only [far64At]
  rw [h1]
  exact (place_is h).2

/-- The number itself. -/
def Said.says : Said → Nat
  | here v | far v => v

theorem Said.says_plain (v : Nat) : (Said.plain v).says = v := by unfold Said.plain; split <;> rfl

/-- A number that's said by itself, or as a far one. -/
theorem next64_is {all : List Nat} {s : Said} {w : Nat} {y : Bytes} (small : s.Small) (h : ∀ x ∈ s.gather, x ∈ all) (l : all.length ≤ 2 ^ 24) (b : Begins w (s.put all ++ y)) :
    (next64 all (width all.length) s.class_ w).1 = some s.says ∧ Begins (next64 all (width all.length) s.class_ w).2 y := by
  cases s with
  | far v =>
    have := far64At_is (h v (by simp [Said.gather])) l b
    simpa [next64, Said.class_, Said.says] using this
  | here v =>
    have key : ∀ n (x : Bytes), n ≤ 2 → x.length = n → le x = v → Begins w (x ++ y) → (next64 all (width all.length) n w).1 = some v ∧ Begins (next64 all (width all.length) n w).2 y := by
      intro n x n2 e1 e2 b
      obtain ⟨h2, h3⟩ := nextBytes_of b (by omega) e1
      unfold next64
      rw [ite_eq_right (by omega)]
      exact ⟨by dsimp only; rw [h2, e2], h3⟩
    simp only [Said.Small] at small
    simp only [Said.put, Said.class_] at b ⊢
    by_cases h0 : v = 0
    · rw [ite_eq_left h0] at b ⊢; exact key 0 [] (by decide) rfl h0.symm b
    · rw [ite_eq_right h0] at b ⊢
      by_cases h1 : v ≤ 0xFF
      · rw [ite_eq_left h1] at b ⊢; exact key 1 _ (by decide) (by simp) (le_bytes_of_lt (by omega)) b
      · rw [ite_eq_right h1] at b ⊢; exact key 2 _ (by decide) (by simp) (le_bytes_of_lt (by omega)) b

theorem name_control {r : NameRow} (h : r.what < 4) : r.control.toNat &&& 3 = r.what ∧ r.control.toNat >>> 2 &&& 3 = r.first.class_ ∧ r.control.toNat >>> 4 = r.second.class_ ∧ (r.control.toNat = 0 ↔ r.what = 0 ∧ r.first.class_ = 0 ∧ r.second.class_ = 0) := by
  have key : ∀ a b c : Fin 4, (UInt8.ofNat (a.val ||| b.val <<< 2 ||| c.val <<< 4)).toNat &&& 3 = a.val ∧ (UInt8.ofNat (a.val ||| b.val <<< 2 ||| c.val <<< 4)).toNat >>> 2 &&& 3 = b.val ∧
      (UInt8.ofNat (a.val ||| b.val <<< 2 ||| c.val <<< 4)).toNat >>> 4 = c.val ∧ ((UInt8.ofNat (a.val ||| b.val <<< 2 ||| c.val <<< 4)).toNat = 0 ↔ a.val = 0 ∧ b.val = 0 ∧ c.val = 0) := by decide
  exact key ⟨r.what, h⟩ ⟨_, r.first.class_lt⟩ ⟨_, r.second.class_lt⟩

/-- **A row gives the name that was written,** and the next one goes by the same as it was written by. -/
theorem nameOf_is {all : List Nat} {r w last next : Nat} {n : Name} (fits : n.Fits r) (hr : r < 2 ^ 32) (l : all.length ≤ 2 ^ 24) (h : ∀ x ∈ (nameRowOf r last next n).1.gather, x ∈ all)
    (b : Begins w ((nameRowOf r last next n).1.put all)) : nameOf all (width all.length) r (nameRowOf r last next n).1.control.toNat w last next = ok (n, (nameRowOf r last next n).2.1, (nameRowOf r last next n).2.2) := by
  -- the prefix
  have pre : ∀ {p : Nat} {y : Bytes}, p < r → (∀ x ∈ (prefixSaid r p last).gather, x ∈ all) → Begins w ((prefixSaid r p last).put all ++ y) →
      ∃ w', prefixOf all (width all.length) (prefixSaid r p last).class_ r last w = ok (p, w') ∧ Begins w' y := by
    intro p y hp g b
    unfold prefixOf
    by_cases e : p = last
    · have e' : prefixSaid r p last = .here 0 := by unfold prefixSaid; rw [ite_eq_left e]
      rw [e'] at b ⊢
      exact ⟨w, by rw [e]; rfl, by simpa [Said.put] using b⟩
    · by_cases near : 1 ≤ r - p ∧ r - p ≤ 0xFFFF
      · have e' : prefixSaid r p last = .here (r - p) := by unfold prefixSaid; rw [ite_eq_right e, ite_eq_left near]
        rw [e'] at b g ⊢
        obtain ⟨k1, k2⟩ := next64_is (s := .here (r - p)) (by simp only [Said.Small]; omega) g l b
        have c0 : (Said.here (r - p)).class_ ≠ 0 ∧ (Said.here (r - p)).class_ ≠ 3 := by
          simp only [Said.class_]
          rw [ite_eq_right (by omega)]
          split <;> omega
        rw [ite_eq_right c0.1, ite_eq_right c0.2]
        cases e2 : next64 all (width all.length) (Said.here (r - p)).class_ w with
        | mk v w2 =>
        rw [e2] at k1 k2
        simp only at k1 k2
        subst k1
        simp only [of_some, ok_then, Said.says]
        rw [show (decide ((r - p) % 2 ^ 32 ≤ r)) = true by simp; omega]
        simp only [when_true, ok_then]
        refine ⟨_, ?_, k2⟩
        congr 2; omega
      · have e' : prefixSaid r p last = .far p := by unfold prefixSaid; rw [ite_eq_right e, ite_eq_right near]
        rw [e'] at b g ⊢
        obtain ⟨k1, k2⟩ := far64At_is (g p (by simp [Said.gather])) l b
        rw [ite_eq_right (by simp [Said.class_]), ite_eq_left (by rfl)]
        cases e2 : far64At all (width all.length) w with
        | mk v w2 =>
        rw [e2] at k1 k2
        simp only at k1 k2
        subst k1
        simp only [to32, of_some, ok_then]
        rw [ite_eq_left (by omega)]
        exact ⟨_, rfl, k2⟩
  -- the string
  have text : ∀ {s w : Nat}, s < 2 ^ 32 → (∀ x ∈ (stringSaid s next).gather, x ∈ all) → Begins w ((stringSaid s next).put all) →
      stringOf all (width all.length) (stringSaid s next).class_ next w = ok s := by
    intro s w hs g b
    unfold stringOf
    by_cases e : next = s
    · have e' : stringSaid s next = .here 0 := by unfold stringSaid; rw [ite_eq_left e]
      rw [e', ← e]; rfl
    · by_cases near : 1 ≤ s ∧ s ≤ 0xFFFF
      · have e' : stringSaid s next = .here s := by unfold stringSaid; rw [ite_eq_right e, ite_eq_left near]
        rw [e'] at b g ⊢
        obtain ⟨k1, -⟩ := next64_is (s := .here s) (y := []) (by simp only [Said.Small]; omega) g l (by simpa using b)
        have c0 : (Said.here s).class_ ≠ 0 := by
          simp only [Said.class_]
          rw [ite_eq_right (by omega)]
          split <;> omega
        rw [ite_eq_right c0, k1]
        simp only [to32, of_some, ok_then, Said.says]
        rw [ite_eq_left hs]
      · have e' : stringSaid s next = .far s := by unfold stringSaid; rw [ite_eq_right e, ite_eq_right near]
        rw [e'] at b g ⊢
        obtain ⟨k1, -⟩ := next64_is (s := .far s) (y := []) trivial g l (by simpa using b)
        rw [ite_eq_right (by simp [Said.class_]), k1]
        simp only [to32, of_some, ok_then, Said.says]
        rw [ite_eq_left hs]
  have what4 : (nameRowOf r last next n).1.what < 4 := by cases n <;> simp [nameRowOf]
  obtain ⟨c1, c2, c3, c4⟩ := name_control what4
  unfold nameOf
  simp only
  rw [c1, c2, c3]
  cases n with
  | anonymous =>
    have z := c4.mpr ⟨rfl, rfl, rfl⟩
    rw [z]; rfl
  | str p s =>
    simp only [nameRowOf, NameRow.put, NameRow.gather, List.mem_append, or_imp, forall_and] at b h
    obtain ⟨w', e1, e2⟩ := pre fits.1 h.1 b
    rw [show (nameRowOf r last next (.str p s)).1.what = 1 from rfl, ite_eq_right (by decide), show (nameRowOf r last next (.str p s)).1.first = prefixSaid r p last from rfl, e1]
    simp only [ok_then]
    rw [ite_eq_right (by decide), show (nameRowOf r last next (.str p s)).1.second = stringSaid s next from rfl, text (by have := fits.2; omega) h.2 e2]
    simp only [ok_then, ↓reduceIte]
    rw [Nat.mod_eq_of_lt fits.2]; rfl
  | bigNum p s =>
    simp only [nameRowOf, NameRow.put, NameRow.gather, List.mem_append, or_imp, forall_and] at b h
    obtain ⟨w', e1, e2⟩ := pre fits.1 h.1 b
    rw [show (nameRowOf r last next (.bigNum p s)).1.what = 3 from rfl, ite_eq_right (by decide), show (nameRowOf r last next (.bigNum p s)).1.first = prefixSaid r p last from rfl, e1]
    simp only [ok_then]
    rw [ite_eq_right (by decide), show (nameRowOf r last next (.bigNum p s)).1.second = stringSaid s next from rfl, text (by have := fits.2; omega) h.2 e2]
    simp only [ok_then]
    rw [ite_eq_right (by decide), Nat.mod_eq_of_lt fits.2]; rfl
  | num p k =>
    simp only [nameRowOf, NameRow.put, NameRow.gather, List.mem_append, or_imp, forall_and] at b h
    obtain ⟨w', e1, e2⟩ := pre fits.1 h.1 b
    obtain ⟨k1, -⟩ := next64_is (s := .plain k) (y := []) (Said.small_plain k) h.2 l (by simpa using e2)
    rw [show (nameRowOf r last next (.num p k)).1.what = 2 from rfl, ite_eq_right (by decide), show (nameRowOf r last next (.num p k)).1.first = prefixSaid r p last from rfl, e1]
    simp only [ok_then, ↓reduceIte]
    rw [show (nameRowOf r last next (.num p k)).1.second = .plain k from rfl, k1]
    rw [Said.says_plain]; rfl

/-! ## A piece that was written -/

theorem length_nameRows (r last next : Nat) (ns : List Name) : (nameRows r last next ns).length = ns.length := by
  induction ns generalizing r last next with
  | nil => rfl
  | cons n ns ih => simp [nameRows, ih]

/-- Each row that was written is a name's, in its order. -/
theorem mem_nameRows {r last next : Nat} {ns : List Name} {y : NameRow} (h : y ∈ nameRows r last next ns) : ∃ i n l m, ns[i]? = some n ∧ y = (nameRowOf (r + i) l m n).1 := by
  induction ns generalizing r last next with
  | nil => simp [nameRows] at h
  | cons n ns ih =>
    rcases List.mem_cons.mp h with e | h
    · exact ⟨0, n, last, next, rfl, e⟩
    · obtain ⟨i, m, l, k, h1, h2⟩ := ih h
      exact ⟨i + 1, m, l, k, by simpa using h1, by rw [h2, show r + 1 + i = r + (i + 1) by omega]⟩

theorem parseNames_put {b : Bytes} {all : List Nat} {first i p last next : Nat} {ns : List Name} (l : all.length ≤ 2 ^ 24) (fits : ∀ (j : Nat) (n : Name), ns[j]? = some n → n.Fits (first + i + j)) (hr : first + i + ns.length ≤ 2 ^ 32)
    (h : ∀ y ∈ nameRows (first + i) last next ns, ∀ x ∈ y.gather, x ∈ all) (st : Stands b p ((nameRows (first + i) last next ns).map (NameRow.put all)).flatten)
    (hp : p + ((nameRows (first + i) last next ns).map (NameRow.put all)).flatten.length + 8 ≤ b.length) :
    parseNames b all (width all.length) first i ((nameRows (first + i) last next ns).map NameRow.control) p last next = ok (ns, p + ((nameRows (first + i) last next ns).map (NameRow.put all)).flatten.length) := by
  induction ns generalizing i p last next with
  | nil => simp [nameRows, parseNames]
  | cons n ns ih =>
    simp only [List.length_cons] at hr
    simp only [nameRows, List.map_cons, List.flatten_cons, List.length_append, List.mem_cons, forall_eq_or_imp] at h st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    have what4 : (nameRowOf (first + i) last next n).1.what < 4 := by cases n <;> simp [nameRowOf]
    obtain ⟨c1, c2, c3, c4⟩ := name_control what4
    have hf := fits 0 n rfl
    rw [Nat.add_zero] at hf
    have w3 := (width_is all.length).2.1
    have len : ((nameRowOf (first + i) last next n).1.put all).length = long4 (width all.length) (nameRowOf (first + i) last next n).1.first.class_ + long4 (width all.length) (nameRowOf (first + i) last next n).1.second.class_ := by
      simp only [NameRow.put, List.length_append, Said.length_put]
    have a1 := long4_le (w := width all.length) (k := (nameRowOf (first + i) last next n).1.first.class_) w3
    have a2 := long4_le (w := width all.length) (k := (nameRowOf (first + i) last next n).1.second.class_) w3
    obtain ⟨word, g1, g2⟩ := st1.word (by omega) (by omega)
    have g1' : le <$> get b p 8 = ok word := by
      unfold wordAt at g1
      rw [cut_of (by omega)] at g1
      rw [get_of (by omega)]; exact g1
    rw [parseNames]
    simp only
    rw [ite_eq_right (by rw [c3]; have := (nameRowOf (first + i) last next n).1.second.class_lt; omega), g1']
    simp only [ok_then]
    rw [nameOf_is hf (by omega) l h.1 g2]
    simp only [ok_then]
    rw [c2, c3, Nat.add_assoc p, ← len]
    have := ih (i := i + 1) (p := p + ((nameRowOf (first + i) last next n).1.put all).length) (last := (nameRowOf (first + i) last next n).2.1) (next := (nameRowOf (first + i) last next n).2.2)
      (fun j m hj => by have := fits (j + 1) m (by simpa using hj); rwa [show first + i + (j + 1) = first + (i + 1) + j by omega] at this) (by omega) h.2 st2 (by rw [show first + (i + 1) = first + i + 1 by omega]; omega)
    rw [show first + (i + 1) = first + i + 1 by omega] at this
    rw [this]
    simp only [ok_then, Nat.add_assoc]

/-- **Names: whoever reads what was written gets the same,** each of them. -/
theorem names_are_read {from_ : Nat} {ns : List Name} {spare : Bytes} (hs : spare.length = SPARE) (fits : ∀ (i : Nat) (n : Name), ns[i]? = some n → n.Fits (from_ + i)) (rows : ns.length ≤ 2 ^ 13) (top : from_ + ns.length ≤ 2 ^ 32)
    (len : (putNames from_ ns).length < 2 ^ 32) :
    ∃ size, nameSize (putNames from_ ns ++ spare) ns.length = ok size ∧ ∀ to : Bytes, to.length = size → ∃ w, nameWork (putNames from_ ns ++ spare) from_ ns.length to = ok w ∧ ∀ (i : Nat) (n : Name), ns[i]? = some n → (nameAt w ns.length i >>= nameRight (from_ + i)) = ok n := by
  unfold putNames at len ⊢
  simp only at len ⊢
  generalize hfar : done ((nameRows from_ 0 0 ns).map NameRow.gather).flatten = far at *
  have rising : Rising far := hfar ▸ rising_done _
  have members : ∀ r ∈ nameRows from_ 0 0 ns, ∀ x ∈ r.gather, x ∈ far := by
    intro r hr x hx
    rw [← hfar, mem_done]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hx⟩
  have lt64 : ∀ x ∈ far, x < 2 ^ 64 := by
    intro x hx
    rw [← hfar, mem_done] at hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, n, la, ne, hn, rfl⟩ := mem_nameRows hr
    have hi := (List.getElem?_eq_some_iff.mp hn).1
    have f := fits i n hn
    have pre : ∀ {p : Nat}, p < from_ + i → ∀ x ∈ (prefixSaid (from_ + i) p la).gather, x < 2 ^ 64 := fun {p} hp x hx => by
      unfold prefixSaid at hx
      split at hx
      · simp [Said.gather] at hx
      · split at hx <;> simp [Said.gather] at hx; omega
    have text : ∀ {s : Nat}, s < 2 ^ 32 → ∀ x ∈ (stringSaid s ne).gather, x < 2 ^ 64 := fun {s} hs x hx => by
      unfold stringSaid at hx
      split at hx
      · simp [Said.gather] at hx
      · split at hx <;> simp [Said.gather] at hx; omega
    cases n with
    | anonymous => simp [nameRowOf, NameRow.gather, Said.gather] at hx
    | str p s =>
      simp only [nameRowOf, NameRow.gather, List.mem_append] at hx
      rcases hx with hx | hx
      · exact pre f.1 x hx
      · exact text (by have := f.2; omega) x hx
    | bigNum p s =>
      simp only [nameRowOf, NameRow.gather, List.mem_append] at hx
      rcases hx with hx | hx
      · exact pre f.1 x hx
      · exact text (by have := f.2; omega) x hx
    | num p k =>
      simp only [nameRowOf, NameRow.gather, List.mem_append] at hx
      rcases hx with hx | hx
      · exact pre f.1 x hx
      · unfold Said.plain at hx
        split at hx <;> simp [Said.gather] at hx
        rw [hx]; exact f.2
  have few : far.length ≤ 2 ^ 24 := by
    have h1 := length_done ((nameRows from_ 0 0 ns).map NameRow.gather).flatten
    rw [hfar] at h1
    have h2 : ∀ l : List NameRow, ((l.map NameRow.gather).flatten).length ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        have g : ∀ s : Said, s.gather.length ≤ 1 := fun s => by cases s <;> simp [Said.gather]
        have := g a.first; have := g a.second
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, NameRow.gather]; omega
    have := h2 (nameRows from_ 0 0 ns)
    rw [length_nameRows] at this
    omega
  -- where everything stands
  let controls := (nameRows from_ 0 0 ns).map NameRow.control
  let numbers := ((nameRows from_ 0 0 ns).map (NameRow.put far)).flatten
  have lc : controls.length = ns.length := by simp [controls, length_nameRows]
  change ∃ size, nameSize (putFar far LONG ++ controls ++ numbers ++ spare) ns.length = ok size ∧ ∀ to : Bytes, to.length = size → ∃ w, nameWork (putFar far LONG ++ controls ++ numbers ++ spare) from_ ns.length to = ok w ∧ _
  change (putFar far LONG ++ controls ++ numbers).length < 2 ^ 32 at len
  generalize hb : putFar far LONG ++ controls ++ numbers ++ spare = b at *
  have st : Stands b 0 (putFar far LONG ++ controls ++ numbers) := hb ▸ .whole _ _
  have lb : b.length = (putFar far LONG).length + ns.length + numbers.length + 16 := by rw [← hb]; simp only [List.length_append, lc, hs, SPARE]
  simp only [List.length_append, lc] at len
  obtain ⟨st1, st3⟩ := st.split
  obtain ⟨st1, st2⟩ := st1.split
  unfold putFar at st1
  obtain ⟨sa, sb⟩ := st1.split
  have lf : (putFar far LONG).length = (putNumber far.length).length + (putAll LONG far).length := by simp [putFar]
  have more : far.length ≤ (putAll LONG far).length := length_putAll fun m hm => (how_long (steps_lt lt64 m hm)).2.1
  have n1 := (putNumber_length (v := far.length) (by omega)).1
  have rc : readCount b 0 = ok (far.length, (putNumber far.length).length) := by
    have := readCount_put sa (by omega) (by omega) (by omega)
    rwa [Nat.zero_add] at this
  simp only [Nat.zero_add, List.length_append, lc] at sb st2 st3
  have fa : far64 b (putNumber far.length).length far.length = ok (far, (putFar far LONG).length) := by rw [far64_is rising lt64 sb (by unfold SPARE; omega), lf]
  have ow : own b (putFar far LONG).length ns.length = ok controls := by have := st2.own (by rw [lc]; unfold SPARE; omega); rwa [lc] at this
  have pa : parseNames b far (width far.length) from_ 0 controls ((putFar far LONG).length + ns.length) 0 0 = ok (ns, (putFar far LONG).length + ns.length + numbers.length) :=
    parseNames_put (i := 0) few (by simpa using fits) (by simpa using top) (by simpa using members) (by simpa using st3) (by simp only [Nat.add_zero]; show _ + numbers.length + 8 ≤ _; omega)
  refine ⟨8 * (nameLarge ns.length + ns.length + far.length), by unfold nameSize; rw [rc]; rfl, fun to size => ?_⟩
  rcases nameWork_is rc size top with ⟨-, no⟩ | ⟨w, far', q, cs, ns', e, e1, e2, e3, e4, -, -, at_⟩
  · exact absurd (by omega) (no far _ controls ns _ fa ow pa)
  · rw [fa] at e2; cases e2
    rw [ow] at e3; cases e3
    rw [pa] at e4; cases e4
    refine ⟨w, e1, fun i n hn => ?_⟩
    rw [at_ i n hn]
    simp only [ok_then]
    have f := fits i n hn
    cases n with
    | anonymous => simp only [Name.Fits] at f; simp [nameRight, f]
    | str p s => simp [nameRight, f.1]
    | bigNum p s => simp [nameRight, f.1]
    | num p k => simp [nameRight, f.1]

end RowsOfAFile

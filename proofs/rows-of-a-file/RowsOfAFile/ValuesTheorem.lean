import RowsOfAFile.ValuesWritten

/-!
# Values: the two theorems
-/

namespace RowsOfAFile

open Out

theorem Stands.unique {b x y : Bytes} {p : Nat} (h : Stands b p x) (g : Stands b p y) (l : x.length = y.length) : x = y := by
  rw [← h.drop, ← g.drop, l]

theorem Stands.sub {b x : Bytes} {p i n : Nat} (h : Stands b p x) (l : i + n ≤ x.length) : Stands b (p + i) ((x.drop i).take n) := by
  obtain ⟨h1, h2⟩ := stands_iff.mp h
  refine stands_iff.mpr ⟨by simp; omega, fun j hj => ?_⟩
  simp only [List.length_take, List.length_drop] at hj
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← h2 (i + j) (by omega), Nat.add_assoc]

/-- Whoever goes over the same rows from the same beginning comes to the same. -/
theorem Runs.same {b : Bytes} {shapes : List Shape} {S T : Nat → Counted} {says : Bytes} (h : Runs b shapes S 0 says) (g : Runs b shapes T 0 says) (e : S 0 = T 0) {i : Nat} (hi : i ≤ says.length) : S i = T i := by
  induction i with
  | zero => exact e
  | succ i ih =>
    obtain ⟨c, sh, r, sc, h1, h2⟩ := h i (by omega)
    obtain ⟨c', sh', r', sc', g1, g2⟩ := g i (by omega)
    rw [Nat.zero_add] at h2 g2
    rw [h1] at g1; cases g1
    rw [ih (by omega), g2] at h2
    have := Out.ok.inj h2
    simp only [Prod.mk.injEq] at this
    exact this.2.2.2.symm

/-- The loop over a value's references. -/
theorem refsFrom_is {b : Bytes} {w : Words} {f : Found} {id width : Nat} (pos : Nat → Nat) (xs : List Ref) (cs : Bytes) (i : Nat) (l : xs.length = cs.length)
    (h : ∀ j x, xs[j]? = some x → ∃ c, cs[j]? = some c ∧ refRead b w f id (i + j) c.toNat (pos (i + j)) width = ok (x, pos (i + j + 1))) : refsFrom b w f id width i cs (pos i) = ok xs := by
  induction xs generalizing cs i with
  | nil => cases cs with
    | nil => rfl
    | cons => simp at l
  | cons x xs ih =>
    cases cs with
    | nil => simp at l
    | cons c cs =>
      obtain ⟨c', h1, h2⟩ := h 0 x rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
      rw [Nat.add_zero] at h2
      rw [refsFrom, h2]
      simp only [ok_then]
      rw [ih cs (i + 1) (by simpa using l) fun j x hj => by
        obtain ⟨c', g1, g2⟩ := h (j + 1) x (by simpa using hj)
        rw [show i + (j + 1) = i + 1 + j by omega] at g2
        exact ⟨c', by simpa using g1, g2⟩]
      simp only [ok_then]

/-! ## Where a value's references are among all of them -/

def refsBefore (vs : List Value) (i : Nat) : Nat := ((vs.take i).map fun v => v.refs.length).sum

theorem length_refRows (r : Nat) (vs : List Value) : (refRows r vs).length = (vs.map fun v => v.refs.length).sum := by
  induction vs generalizing r with
  | nil => rfl
  | cons v vs ih => simp [refRows, ih]

theorem refRows_at {vs : List Value} {r i j : Nat} {v : Value} {x : Ref} (hv : vs[i]? = some v) (hx : v.refs[j]? = some x) : (refRows r vs)[refsBefore vs i + j]? = some (refRowOf (r + i) x) := by
  induction vs generalizing r i with
  | nil => simp at hv
  | cons a vs ih =>
    cases i with
    | zero =>
      simp at hv; subst hv
      have : j < a.refs.length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [refRows, refsBefore, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]
      rw [List.getElem?_append_left (by simpa using this)]
      simp [hx]
    | succ i =>
      have := ih (r := r + 1) (by simpa using hv)
      simp only [refRows, refsBefore, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [List.getElem?_append_right (by simp; omega), List.length_map, show a.refs.length + ((vs.take i).map fun v => v.refs.length).sum + j - a.refs.length = refsBefore vs i + j by unfold refsBefore; omega, this]
      rw [show r + 1 + i = r + (i + 1) by omega]

theorem mem_refRows {vs : List Value} {r : Nat} {y : RefRow} (h : y ∈ refRows r vs) : ∃ i v x, vs[i]? = some v ∧ x ∈ v.refs ∧ y = refRowOf (r + i) x := by
  induction vs generalizing r with
  | nil => simp [refRows] at h
  | cons a vs ih =>
    simp only [refRows, List.mem_append, List.mem_map] at h
    rcases h with ⟨x, h1, rfl⟩ | h
    · exact ⟨0, a, x, rfl, h1, rfl⟩
    · obtain ⟨i, v, x, h1, h2, h3⟩ := ih h
      exact ⟨i + 1, v, x, by simpa using h1, h2, by rw [h3, show r + 1 + i = r + (i + 1) by omega]⟩

theorem mem_farOf {rows : List RefRow} {k n : Nat} : n ∈ farOf rows k ↔ ∃ x ∈ rows, x.isFar = true ∧ x.kind = k ∧ x.number = n := by
  simp only [farOf, mem_done, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, h4⟩; exact ⟨x, h1, h2, h3, h4⟩
  · rintro ⟨x, h1, h2, h3, h4⟩; exact ⟨x, ⟨h1, h2, h3⟩, h4⟩

theorem foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) := by
  induction l generalizing a with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, h2⟩

theorem mostFar_is (far : Nat → List Nat) {k : Nat} (h : k < 8) : (far k).length ≤ mostFar far :=
  (foldl_max ((List.range 8).map fun k => (far k).length) 0).2 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩)

/-- A reference's control byte says how many bytes stand behind it. -/
theorem length_of_ref {far : Nat → List Nat} {r W : Nat} {x : Ref} (hp : (refRowOf r x).isFar = true → place (far x.kind) x.number < 2 ^ (4 + 8 * W)) :
    long4 W (howOf (refControl (saidOf far W (refRowOf r x))).toNat) = (refBytes (saidOf far W (refRowOf r x))).length := by
  obtain ⟨-, e | ⟨here, -, e2, e⟩⟩ := refRowOf_is r x
  · rw [e] at hp ⊢
    simp only [saidOf, ↓reduceIte, refBytes, length_bytes]
    rw [(refControl_is (by decide) (number_back (hp rfl)).1).1]; rfl
  · rw [e]
    simp only [saidOf, Bool.false_eq_true, ↓reduceIte, refBytes, length_bytes]
    obtain ⟨m1, m2⟩ := moreOf_is e2
    rw [(refControl_is (by omega) (number_back m2).1).1]
    have : moreOf here = 0 ∨ moreOf here = 1 ∨ moreOf here = 2 := by omega
    rcases this with q | q | q <;> rw [q] <;> rfl

theorem wrote_counts (shapes : List Shape) (p : Nat) (vs : List Value) (j : Nat) : (wrote shapes p vs j).counts = p + ((vs.take j).map fun v => (countsOf shapes v).length).sum := by
  unfold wrote; simp only; rw [length_flatten_map]

theorem far_lt {vs : List Value} {r : Nat} (fits : ∀ (i : Nat) (v : Value), vs[i]? = some v → v.Fits (r + i)) (top : r + vs.length ≤ 2 ^ 32) (k : Nat) : ∀ n ∈ farOf (refRows r vs) k, n < farLimit k := by
  intro n hn
  obtain ⟨y, h1, h2, h3, h4⟩ := mem_farOf.mp hn
  obtain ⟨i, v, x, g1, g2, rfl⟩ := mem_refRows h1
  have f := (fits i v g1).refs x g2
  have li := (List.getElem?_eq_some_iff.mp g1).1
  obtain ⟨-, e | ⟨here, -, -, e⟩⟩ := refRowOf_is (r + i) x
  · rw [e] at h3 h4
    simp only at h3 h4
    subst h3; subst h4
    unfold farLimit
    cases x <;> simp only [Ref.kind, Ref.number, Ref.Fits] at f ⊢ <;> simp <;> omega
  · rw [e] at h2; cases h2

/-- How many words the objects of some values have: three for each, one for each of their references, and no more than one for each byte of scalars. -/
theorem words_le (vs : List Value) : (vs.map Value.words).sum ≤ 4 * vs.length + (vs.map fun v => v.refs.length).sum + (vs.map fun v => v.scalars.length).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have : v.words ≤ 4 + v.refs.length + v.scalars.length := by unfold Value.words objectWords; split <;> omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- **Values: whoever reads what was written gets the same,** of each value its kind, its tag, its scalars and its references, one by one or each by itself. `shapes` are the file's (`Source::shapes`): each value's is among them. -/
theorem values_are_read {from_ : Nat} {vs : List Value} {shapes : List Shape} {spare : Bytes} (hs : spare.length = SPARE) (fits : ∀ (i : Nat) (v : Value), vs[i]? = some v → v.Fits (from_ + i))
    (mem : ∀ v ∈ vs, shapeOf v ∈ shapes) (few : shapes.length ≤ 2 ^ 32) (rows : vs.length ≤ 2 ^ 13) (top : from_ + vs.length ≤ 2 ^ 32) (most : mostFar (farOf (refRows from_ vs)) ≤ 2 ^ 28)
    (len : (putValues shapes from_ vs).length < 2 ^ 32) (small : (vs.map Value.words).sum < 2 ^ 32) :
    ∃ size, valueSize (putValues shapes from_ vs ++ spare) vs.length = ok size ∧ ∀ to : Words, to.len = size → ∃ w, valueWork (putValues shapes from_ vs ++ spare) vs.length shapes (vs.map Value.words).sum to = ok w ∧ ∀ (i : Nat) (v : Value), vs[i]? = some v → ∃ f, valueRow (putValues shapes from_ vs ++ spare) shapes w i = ok f ∧
      f.shape.kind = v.kind ∧ f.shape.tag = v.tag ∧ f.n = v.refs.length ∧ f.scalars = v.scalars ∧
      (∀ (j : Nat) (x : Ref), v.refs[j]? = some x → refGet (putValues shapes from_ vs ++ spare) w f (from_ + i) j = ok x) ∧ refsAll (putValues shapes from_ vs ++ spare) w f (from_ + i) = ok v.refs := by
  have limits := far_lt fits top
  have rising : ∀ k, Rising (farOf (refRows from_ vs) k) := fun k => rising_done _
  unfold putValues at len ⊢
  simp only at len ⊢
  generalize hfar : farOf (refRows from_ vs) = far at *
  have hW := valueWidth_is (mostFar far)
  have hWf := valueWidth_fits most
  generalize hWd : valueWidth (mostFar far) = W at *
  -- the references as they're said
  have placed : ∀ {i j : Nat} {v : Value} {x : Ref}, vs[i]? = some v → v.refs[j]? = some x → (refRowOf (from_ + i) x).isFar = true → x.number ∈ far x.kind := by
    intro i j v x hv hx hf
    rw [← hfar, mem_farOf]
    refine ⟨refRowOf (from_ + i) x, List.mem_of_getElem? (refRows_at hv hx), hf, (refRowOf_is _ _).1, ?_⟩
    obtain ⟨-, e | ⟨here, -, -, e⟩⟩ := refRowOf_is (from_ + i) x
    · rw [e]
    · rw [e] at hf; cases hf
  have kind8 : ∀ x : Ref, x.kind < 8 := fun x => by have := kind_lt x; omega
  have placeW : ∀ {i j : Nat} {v : Value} {x : Ref}, vs[i]? = some v → v.refs[j]? = some x → (refRowOf (from_ + i) x).isFar = true → place (far x.kind) x.number < 2 ^ (4 + 8 * W) := by
    intro i j v x hv hx hf
    have := (place_is (placed hv hx hf)).1
    have := mostFar_is far (kind8 x)
    omega
  let said := (refRows from_ vs).map (saidOf far W)
  let counts8 := ((List.range 8).map fun k => putNumber (far k).length).flatten
  let fars8 := ((List.range 8).map fun k => putAll (ofKind k) (far k)).flatten
  let says := vs.map fun v => UInt8.ofNat (min (shapes.idxOf (shapeOf v)) RARE)
  let counts := (vs.map (countsOf shapes)).flatten
  let kinds := (vs.map ownKinds).flatten
  let controls := said.map refControl
  let numbers := (said.map refBytes).flatten
  let scalars := (vs.map Value.scalars).flatten
  change ∃ size, valueSize (counts8 ++ fars8 ++ says ++ counts ++ kinds ++ controls ++ numbers ++ scalars ++ spare) vs.length = ok size ∧ ∀ to : Words, to.len = size → ∃ w, valueWork (counts8 ++ fars8 ++ says ++ counts ++ kinds ++ controls ++ numbers ++ scalars ++ spare) vs.length shapes (vs.map Value.words).sum to = ok w ∧ _
  change (counts8 ++ fars8 ++ says ++ counts ++ kinds ++ controls ++ numbers ++ scalars).length < 2 ^ 32 at len
  generalize hb : counts8 ++ fars8 ++ says ++ counts ++ kinds ++ controls ++ numbers ++ scalars ++ spare = b at *
  have st : Stands b 0 (counts8 ++ fars8 ++ says ++ counts ++ kinds ++ controls ++ numbers ++ scalars) := hb ▸ .whole _ _
  have lb : b.length = counts8.length + fars8.length + says.length + counts.length + kinds.length + controls.length + numbers.length + scalars.length + 16 := by rw [← hb]; simp only [List.length_append, hs, SPARE]
  simp only [List.length_append] at len
  -- where everything stands
  obtain ⟨st, stScalars⟩ := st.split
  obtain ⟨st, stNumbers⟩ := st.split
  obtain ⟨st, stControls⟩ := st.split
  obtain ⟨st, stKinds⟩ := st.split
  obtain ⟨st, stCounts⟩ := st.split
  obtain ⟨st, stSays⟩ := st.split
  obtain ⟨stCounts8, stFars8⟩ := st.split
  simp only [List.length_append, Nat.zero_add] at stScalars stNumbers stControls stKinds stCounts stSays stFars8
  have lsays : says.length = vs.length := by simp [says]
  have lsaid : said.length = (vs.map fun v => v.refs.length).sum := by simp [said, length_refRows]
  have lcontrols : controls.length = (vs.map fun v => v.refs.length).sum := by simp [controls, lsaid]
  have lcounts : counts.length = (vs.map fun v => (countsOf shapes v).length).sum := length_flatten_map _ _
  have lkinds : kinds.length = (vs.map fun v => (ownKinds v).length).sum := length_flatten_map _ _
  have lscalars : scalars.length = (vs.map fun v => v.scalars.length).sum := length_flatten_map _ _
  have r8 : List.range 8 = List.range' 0 8 := by decide
  -- each far number has a byte at least
  have farLen : ∀ k, k < 8 → (far k).length ≤ fars8.length := by
    intro k hk
    have one : (far k).length ≤ (putAll (ofKind k) (far k)).length := by
      refine length_putAll fun m hm => ?_
      have lim := limits k
      unfold farLimit at lim
      unfold ofKind
      split
      · next z => rw [ite_eq_left z] at lim; exact (how_long (steps_lt lim m hm)).2.1
      · next z => rw [ite_eq_right z] at lim; have := (how_short (steps_lt lim m hm)).2.1; omega
    have : (putAll (ofKind k) (far k)).length ≤ fars8.length := by
      simp only [fars8, List.length_flatten, List.map_map]
      exact mem_le_sum (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    omega
  have farEmpty : ∀ k, (far k).length ≤ b.length := by
    intro k
    by_cases hk : k < 8
    · have := farLen k hk; omega
    · have : far k = [] := by
        rw [← hfar]
        cases e : farOf (refRows from_ vs) k with
        | nil => rfl
        | cons n l =>
          obtain ⟨y, h1, -, h3, -⟩ := mem_farOf.mp (e ▸ List.mem_cons_self : n ∈ farOf (refRows from_ vs) k)
          obtain ⟨i, v, x, -, -, rfl⟩ := mem_refRows h1
          have := (refRowOf_is (from_ + i) x).1
          have := kind8 x
          omega
      rw [this]; simp
  -- the far numbers
  have c8 : farCounts b 8 0 = ok ((List.range' 0 8).map fun k => (far k).length, counts8.length) := by
    have := farCounts_put (b := b) (far := far) 8 0 0 (by rw [← r8]; exact stCounts8) farEmpty (by omega) (by rw [← r8]; show 0 + counts8.length + 8 ≤ _; omega)
    rw [this, ← r8]; simp only [Nat.zero_add]; rfl
  have f8 : parseFars b 0 ((List.range' 0 8).map fun k => (far k).length) counts8.length = ok ((List.range' 0 8).map far, counts8.length + fars8.length) := by
    have := parseFars_put (b := b) (far := far) 8 0 counts8.length (by rw [← r8]; exact stFars8) rising limits (by rw [← r8]; show _ + fars8.length + 16 ≤ _; omega)
    rw [this, ← r8]
  have wordsAll : farWords 0 ((List.range' 0 8).map fun k => (far k).length) ≤ 9 * 2 ^ 28 := by
    have m := fun k h => mostFar_is far (k := k) h
    have m0 := m 0 (by decide); have m1 := m 1 (by decide); have m2 := m 2 (by decide); have m3 := m 3 (by decide)
    have m4 := m 4 (by decide); have m5 := m 5 (by decide); have m6 := m 6 (by decide); have m7 := m 7 (by decide)
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, farWords, wordsOf, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Nat.one_mul]
    omega
  have vf : valueFar b vs.length = ok ((List.range' 0 8).map fun k => (far k).length, firstFar vs.length + farWords 0 ((List.range' 0 8).map fun k => (far k).length), counts8.length) := by
    unfold valueFar
    rw [c8]
    simp only [ok_then]
    rw [ite_eq_left (by unfold firstFar; omega)]
  refine ⟨firstFar vs.length + farWords 0 ((List.range' 0 8).map fun k => (far k).length) + (b.length + 15) / REFS, by unfold valueSize; rw [vf]; rfl, fun to size => ?_⟩
  have most8 : valueWidth (((List.range' 0 8).map fun k => (far k).length).foldl max 0) = W := by rw [← r8]; exact hWd
  -- the rows' counts
  let S := wrote shapes (counts8.length + fars8.length + vs.length) vs
  have s0 : S 0 = ⟨counts8.length + fars8.length + vs.length, 0, 0, 0, 0⟩ := by simp [S, wrote]
  have sEnd : S vs.length = ⟨counts8.length + fars8.length + vs.length + counts.length, controls.length, kinds.length, scalars.length, (vs.map Value.words).sum⟩ := by
    simp only [S, wrote, List.take_length]
    rw [lcontrols, lkinds, lscalars]
  have reads : ∀ {i : Nat} {v : Value}, vs[i]? = some v → (S i).read b shapes (UInt8.ofNat (min (shapes.idxOf (shapeOf v)) RARE)).toNat = ok (shapeOf v, v.refs.length, v.scalars.length, S (i + 1)) := by
    intro i v hv
    have stc : Stands b (S i).counts (countsOf shapes v) := by
      have := stCounts.piece (i := i) (x := countsOf shapes v) (by simp [hv])
      rw [lsays, List.map_map, ← List.map_take] at this
      rw [show (S i).counts = _ from wrote_counts _ _ _ _]
      exact this
    have b1 := sum_take_add (f := fun v : Value => (countsOf shapes v).length) hv
    have b1' := sum_take_map_le vs (fun v => (countsOf shapes v).length) (i + 1)
    have b2 := sum_take_add (f := fun v : Value => v.refs.length) hv
    have b2' := sum_take_map_le vs (fun v => v.refs.length) (i + 1)
    have b3 := sum_take_add (f := fun v : Value => v.scalars.length) hv
    have b3' := sum_take_map_le vs (fun v => v.scalars.length) (i + 1)
    have b4 := sum_take_add (f := fun v : Value => (ownKinds v).length) hv
    have b5 := sum_take_add (f := Value.words) hv
    have b5' := sum_take_map_le vs Value.words (i + 1)
    have hc : (S i).counts = counts8.length + fars8.length + vs.length + ((vs.take i).map fun v => (countsOf shapes v).length).sum := wrote_counts _ _ _ _
    have hr : (S i).refs = ((vs.take i).map fun v => v.refs.length).sum := rfl
    have hsc : (S i).scalars = ((vs.take i).map fun v => v.scalars.length).sum := rfl
    have hc' : (S (i + 1)).counts = counts8.length + fars8.length + vs.length + ((vs.take (i + 1)).map fun v => (countsOf shapes v).length).sum := wrote_counts _ _ _ _
    have hr' : (S (i + 1)).refs = ((vs.take (i + 1)).map fun v => v.refs.length).sum := rfl
    have hm : (S i).mixed = ((vs.take i).map fun v => (ownKinds v).length).sum := rfl
    have hm' : (S (i + 1)).mixed = ((vs.take (i + 1)).map fun v => (ownKinds v).length).sum := rfl
    have hsc' : (S (i + 1)).scalars = ((vs.take (i + 1)).map fun v => v.scalars.length).sum := rfl
    have ho : (S i).objects = ((vs.take i).map Value.words).sum := rfl
    have ho' : (S (i + 1)).objects = ((vs.take (i + 1)).map Value.words).sum := rfl
    have e : S (i + 1) = ⟨(S i).counts + (countsOf shapes v).length, (S i).refs + v.refs.length, (S i).mixed + (ownKinds v).length, (S i).scalars + v.scalars.length, (S i).objects + v.words⟩ := by
      rw [show S (i + 1) = ⟨(S (i + 1)).counts, (S (i + 1)).refs, (S (i + 1)).mixed, (S (i + 1)).scalars, (S (i + 1)).objects⟩ from rfl, hc', hr', hm', hsc', ho', b1, b2, b3, b4, b5, hc, hr, hm, hsc, ho]
      simp only [Nat.add_assoc]
    rw [read_written (fits i v hv) (mem v (List.mem_of_getElem? hv)) few stc (by omega) (by omega) (by omega) (by omega) (by omega), e]
  have runs : Runs b shapes S 0 says := by
    intro j hj
    have hv := List.getElem?_eq_getElem (l := vs) (i := j) (by omega)
    refine ⟨UInt8.ofNat (min (shapes.idxOf (shapeOf vs[j])) RARE), shapeOf vs[j], vs[j].refs.length, vs[j].scalars.length, by simp only [says, List.getElem?_map, hv, Option.map_some], ?_⟩
    rw [Nat.zero_add]
    exact reads hv
  -- the references' lengths
  have lengths : lengthsOf W controls = said.map fun s => (refBytes s).length := by
    simp only [lengthsOf, controls, said, List.map_map]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨i, v, x, h1, h2, rfl⟩ := mem_refRows hy
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h2
    exact length_of_ref (placeW h1 hj)
  have total : (lengthsOf W controls).sum = numbers.length := by rw [lengths]; exact (length_flatten_map _ _).symm
  have os : own b (counts8.length + fars8.length) vs.length = ok says := by have := stSays.own (by rw [lsays]; unfold SPARE; omega); rwa [lsays] at this
  have oc : own b ((S vs.length).counts + (S vs.length).mixed) (S vs.length).refs = ok controls := by
    rw [sEnd]; simp only
    have := stControls.own (by unfold SPARE; omega)
    rwa [lsays] at this
  rcases valueWork_is (objects := (vs.map Value.words).sum) vf size (by omega) with ⟨-, no⟩ | ⟨w, fars, T, says', cs, q, ctl, e1, eo, e2, worked⟩
  · refine absurd ?_ (no _ _ says S controls f8 os s0 runs (by rw [sEnd]) oc)
    rw [most8, total, sEnd]; simp only; omega
  · rw [f8] at e2; cases e2
    rw [most8] at worked
    refine ⟨w, e1, fun i v hv => ?_⟩
    have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
    -- it's the same reading
    have esays : says' = says := worked.shapes_.unique stSays (by rw [worked.count, lsays])
    subst esays
    have eT : ∀ k, k ≤ vs.length → T k = S k := fun k hk => worked.runs.same runs (by rw [worked.start, s0]) (by omega)
    have tEnd := eT vs.length (Nat.le_refl _)
    have ectl := worked.kinds
    rw [tEnd, sEnd] at ectl
    simp only at ectl
    have ecs : cs = controls := by
      refine worked.stands.unique ?_ (by rw [worked.refs, tEnd, sEnd])
      rw [ectl]
      rwa [lsays] at stControls
    subst ecs
    have tRefs : (T vs.length).refs = controls.length := worked.refs.symm
    have hsays : says[i]? = some (UInt8.ofNat (min (shapes.idxOf (shapeOf v)) RARE)) := by simp only [says, List.getElem?_map, hv, Option.map_some]
    have hread := reads hv
    rw [← eT i (by omega), ← eT (i + 1) (by omega)] at hread
    have row := valueRow_is worked (by omega) (by omega) hi hsays hread
    obtain ⟨sh1, sh2, -, -, sh5, sh6⟩ := shapeOf_is (fits i v hv)
    -- where its references, its kinds and its scalars are
    have b2 := sum_take_add (f := fun v : Value => v.refs.length) hv
    have b2' := sum_take_map_le vs (fun v => v.refs.length) (i + 1)
    have b3 := sum_take_add (f := fun v : Value => v.scalars.length) hv
    have b3' := sum_take_map_le vs (fun v => v.scalars.length) (i + 1)
    have ti : T i = S i := eT i (by omega)
    have firstI : (T i).refs = refsBefore vs i := by rw [ti]; rfl
    have before : refsBefore vs i + v.refs.length ≤ controls.length := by rw [lcontrols]; unfold refsBefore; omega
    have hsc : (b.drop (ctl + (T vs.length).refs + (lengthsOf W controls).sum + (T i).scalars)).take v.scalars.length = v.scalars := by
      have := (stScalars.piece (i := i) (x := v.scalars) (by simp [hv])).drop
      rw [List.map_map, ← List.map_take] at this
      rw [ectl, tRefs, total, ti]
      rw [lsays] at this
      exact this
    have hkinds : ∀ {j : Nat} {x : Ref} {f : Found}, f.shape = shapeOf v → f.kinds = (T vs.length).counts + (T i).mixed → v.refs[j]? = some x → refKind b f j = ok x.kind := by
      intro j x f hsh hk hx
      unfold refKind
      rw [hsh]
      rcases sh6 with ⟨h1, h2⟩ | ⟨h1, y, h2, h3⟩ | h1
      · obtain ⟨y, h3, h4⟩ := h2 j x hx
        rw [ite_eq_left h1, h3]
        simp only [of_some, ok_then, h4]
      · rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h1, h2]
        simp only [h3 x (List.mem_of_getElem? hx)]
      · rw [ite_eq_right (by rw [h1]; decide), ite_eq_right (by rw [h1]; decide), hk]
        have own1 : ownKinds v = v.refs.map fun f => UInt8.ofNat f.kind := by unfold ownKinds; rw [ite_eq_left h1]
        have := stKinds.piece (i := i) (x := ownKinds v) (by simp [hv])
        rw [List.map_map, ← List.map_take, lsays] at this
        have hj : j < v.refs.length := (List.getElem?_eq_some_iff.mp hx).1
        have := (stands_iff.mp this).2 j (by rw [own1]; simpa using hj)
        rw [own1] at this
        simp only [List.getElem?_map, hx, Option.map_some] at this
        rw [tEnd, sEnd, ti]
        have := byteAt_is this
        rw [ofNat_is, Nat.mod_eq_of_lt (by have := kind_lt x; omega)] at this
        exact this
    -- a reference
    have one : ∀ {j : Nat} {x : Ref} {f : Found}, f.shape = shapeOf v → f.kinds = (T vs.length).counts + (T i).mixed → v.refs[j]? = some x →
        ∃ c, controls[refsBefore vs i + j]? = some c ∧ refRead b w f (from_ + i) j c.toNat (numbersAt ctl (T vs.length).refs W controls (refsBefore vs i + j)) W = ok (x, numbersAt ctl (T vs.length).refs W controls (refsBefore vs i + j + 1)) := by
      intro j x f hsh hk hx
      have at_ := refRows_at (r := from_) hv hx
      have hsaid : said[refsBefore vs i + j]? = some (saidOf far W (refRowOf (from_ + i) x)) := by simp [said, at_]
      have hc : controls[refsBefore vs i + j]? = some (refControl (saidOf far W (refRowOf (from_ + i) x))) := by simp [controls, hsaid]
      refine ⟨_, hc, ?_⟩
      have here := stNumbers.piece (i := refsBefore vs i + j) (x := refBytes (saidOf far W (refRowOf (from_ + i) x))) (by simp [hsaid])
      have pos : numbersAt ctl (T vs.length).refs W controls (refsBefore vs i + j) = counts8.length + fars8.length + says.length + counts.length + kinds.length + controls.length + ((List.map List.length (said.map refBytes)).take (refsBefore vs i + j)).sum := by
        unfold numbersAt
        have lm : (said.map refBytes).map List.length = said.map fun s => (refBytes s).length := by rw [List.map_map]; rfl
        rw [ectl, tRefs, lengths, lm, lsays]
      rw [← pos] at here
      have le := lengthsOf_take_le W controls (refsBefore vs i + j)
      have := refRead_is worked (f := f) (x := x) (far := far) (id := from_ + i) (i := j) ((fits i v hv).refs x (List.mem_of_getElem? hx)) (by omega) (hkinds hsh hk hx) (by simp [List.getElem?_range' (kind8 x)]) (placed hv hx)
        (by have := mostFar_is far (kind8 x); omega) here (by unfold numbersAt; rw [ectl, tRefs]; omega)
      rw [this]
      congr 2
      unfold numbersAt
      rw [List.take_add_one, List.sum_append, ← Nat.add_assoc]
      congr 1
      rw [lengths]
      simp [hsaid]
    refine ⟨_, row, sh1, sh2, rfl, hsc, fun j x hx => ?_, ?_⟩
    · have hj : j < v.refs.length := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨c, c1, c2⟩ := refGet_is worked (f := ⟨shapeOf v, v.refs.length, (T i).refs, if v.refs.length = 0 then 0 else numbersAt ctl (T vs.length).refs W controls (T i).refs, (T vs.length).counts + (T i).mixed,
        (b.drop (ctl + (T vs.length).refs + (lengthsOf W controls).sum + (T i).scalars)).take v.scalars.length⟩) (id := from_ + i) (j := j) hj (by simp only; omega) (ite_eq_right (by omega))
      rw [c2]
      simp only at c1 ⊢
      rw [firstI] at c1 ⊢
      obtain ⟨c', d1, d2⟩ := one (f := ⟨shapeOf v, v.refs.length, refsBefore vs i, if v.refs.length = 0 then 0 else numbersAt ctl (T vs.length).refs W controls (refsBefore vs i), (T vs.length).counts + (T i).mixed,
        (b.drop (ctl + (T vs.length).refs + (lengthsOf W controls).sum + (T i).scalars)).take v.scalars.length⟩) rfl rfl hx
      rw [c1] at d1; cases d1
      rw [d2]; rfl
    · have get2 : w.get 2 = ok ctl := by have := worked.heads.get (j := 2) rfl; rwa [Nat.zero_add] at this
      have get4 : w.get 4 = ok W := by have := worked.heads.get (j := 4) rfl; rwa [Nat.zero_add] at this
      unfold refsAll
      rw [get2, get4]
      simp only [ok_then]
      rw [firstI]
      have sub := worked.stands.sub (i := refsBefore vs i) (n := v.refs.length) before
      have ln : ((controls.drop (refsBefore vs i)).take v.refs.length).length = v.refs.length := by simp; omega
      have c := sub.cut
      rw [ln] at c
      rw [c]
      simp only [ok_then]
      by_cases z : v.refs.length = 0
      · have : v.refs = [] := by simpa using z
        rw [this]; simp [refsFrom]
      · rw [ite_eq_right z]
        refine refsFrom_is (fun j => numbersAt ctl (T vs.length).refs W controls (refsBefore vs i + j)) v.refs _ 0 ln.symm fun j x hx => ?_
        have hj : j < v.refs.length := (List.getElem?_eq_some_iff.mp hx).1
        obtain ⟨c', d1, d2⟩ := one (f := ⟨shapeOf v, v.refs.length, refsBefore vs i, numbersAt ctl (T vs.length).refs W controls (refsBefore vs i), (T vs.length).counts + (T i).mixed,
          (b.drop (ctl + (T vs.length).refs + (lengthsOf W controls).sum + (T i).scalars)).take v.scalars.length⟩) rfl rfl hx
        refine ⟨c', by rw [List.getElem?_take_of_lt hj, List.getElem?_drop, d1], ?_⟩
        rw [Nat.zero_add]
        exact d2

/-! ## Whatever the bytes are -/

theorem Counted.read_shape {b : Bytes} {shapes : List Shape} {a a' : Counted} {said r sc : Nat} {sh : Shape} (h : a.read b shapes said = ok (sh, r, sc, a')) : sh ∈ shapes := by
  unfold Counted.read at h
  obtain ⟨⟨k, p1⟩, _, h⟩ := then_ok.mp h
  obtain ⟨sh', h1, h⟩ := then_ok.mp h
  obtain ⟨⟨r', p2⟩, _, h⟩ := then_ok.mp h
  obtain ⟨⟨sc', p3⟩, _, h⟩ := then_ok.mp h
  obtain ⟨_, _, h⟩ := then_ok.mp h
  cases h
  cases g : shapes[k]? with
  | none => rw [g] at h1; cases h1
  | some s => rw [g] at h1; cases h1; exact List.mem_of_getElem? g

/-- `ValueView::earlier`: whoever gets a reference compares it with the row it's of. -/
def earlier (id : Nat) (r : Ref) : Out Ref :=
  match r with
  | .value c | .nat c => if c ≥ id then no else ok r
  | r => ok r

/-- What a value refers to comes before it: `ValueView::field`. -/
theorem earlier_ok {id : Nat} {r x : Ref} (h : earlier id r = ok x) : x = r ∧ ∀ c, (x = .value c ∨ x = .nat c) → c < id := by
  cases r with
  | value c => simp only [earlier] at h; split at h; cases h; cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e; omega⟩
  | nat c => simp only [earlier] at h; split at h; cases h; cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e; omega⟩
  | scalar v => cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e⟩
  | name v => cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e⟩
  | level v => cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e⟩
  | expr v => cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e⟩
  | str v => cases h; exact ⟨rfl, fun d e => by rcases e with e | e <;> cases e⟩

theorem refsFrom_calm {b : Bytes} {w : Words} {f : Found} {id width : Nat} (pos : Nat → Nat) (cs : Bytes) (i : Nat)
    (h : ∀ j (c : UInt8), cs[j]? = some c → Calm (refRead b w f id (i + j) c.toNat (pos (i + j)) width) ∧ ∀ r p, refRead b w f id (i + j) c.toNat (pos (i + j)) width = ok (r, p) → p = pos (i + j + 1)) :
    Calm (refsFrom b w f id width i cs (pos i)) := by
  induction cs generalizing i with
  | nil => exact calm_ok _
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := h 0 c rfl
    rw [Nat.add_zero] at h1 h2
    refine calm_then h1 fun a ha => ?_
    obtain ⟨r, p⟩ := a
    have := h2 r p ha
    subst this
    refine calm_then (ih (i + 1) fun j c hc => ?_) fun _ _ => calm_ok _
    have := h (j + 1) c (by simpa using hc)
    rwa [show i + (j + 1) = i + 1 + j by omega] at this

/-- Whoever begins `k` references later gets the same ones, but for those. -/
theorem refsFrom_drop {b : Bytes} {w : Words} {f : Found} {id width : Nat} (pos : Nat → Nat) (k : Nat) (cs : Bytes) (i : Nat) (l : List Ref)
    (h : ∀ j (c : UInt8), cs[j]? = some c → ∀ r p, refRead b w f id (i + j) c.toNat (pos (i + j)) width = ok (r, p) → p = pos (i + j + 1))
    (all : refsFrom b w f id width i cs (pos i) = ok l) : refsFrom b w f id width (i + k) (cs.drop k) (pos (i + k)) = ok (l.drop k) := by
  induction k generalizing cs i l with
  | zero => simpa using all
  | succ k ih =>
    cases cs with
    | nil => rw [refsFrom] at all; cases all; simp [refsFrom]
    | cons c cs =>
      rw [refsFrom] at all
      obtain ⟨⟨r, p⟩, h1, all⟩ := then_ok.mp all
      obtain ⟨m, h2, h3⟩ := then_ok.mp all
      cases h3
      have at_ := h 0 c rfl r p (by rw [Nat.add_zero]; exact h1)
      subst at_
      have := ih cs (i + 1) m (fun j c hc r p e => by
        have := h (j + 1) c (by simpa using hc) r p (by rw [show i + (j + 1) = i + 1 + j by omega]; exact e)
        rw [this]; congr 1; omega) h2
      rw [show i + (k + 1) = i + 1 + k by omega]
      simpa using this

theorem refOf_kind {k v : Nat} {r : Ref} (h : refOf k v = some r) : r.kind = k := by
  unfold refOf at h
  repeat' split at h
  all_goals first | (cases h; simp only [Ref.kind]; omega) | cases h

/-- **Whoever asks first whether a value can have a reference of the kind `kind` (`References::may_be`), and is told no, misses none.** `kinds` are sixteen bytes. -/
theorem refMayBe_is {b : Bytes} {w : Words} {f : Found} {id i kind : Nat} {r : Ref} (k16 : f.shape.kinds.length = 16) (said : refMayBe f kind = false) (g : refGet b w f id i = ok r) : r.kind ≠ kind := by
  unfold refGet at g
  split at g
  · cases g
  rename_i hi
  obtain ⟨_, _, g⟩ := then_ok.mp g
  obtain ⟨_, _, g⟩ := then_ok.mp g
  obtain ⟨_, _, g⟩ := then_ok.mp g
  obtain ⟨_, _, g⟩ := then_ok.mp g
  obtain ⟨⟨r', _⟩, g, e⟩ := then_ok.mp g
  cases e
  unfold refRead at g
  obtain ⟨k, hk, g⟩ := then_ok.mp g
  obtain ⟨_, _, g⟩ := then_ok.mp g
  obtain ⟨v, _, g⟩ := then_ok.mp g
  obtain ⟨r'', g, e⟩ := then_ok.mp g
  cases e
  have same : r.kind = k := by
    cases e : refOf k v with
    | none => rw [e] at g; cases g
    | some x => rw [e] at g; cases g; exact refOf_kind e
  rw [same]
  intro e
  subst e
  unfold refKind at hk
  unfold refMayBe at said
  by_cases each : f.shape.how = EACH
  · rw [ite_eq_left each] at hk said
    obtain ⟨x, hx, hk⟩ := then_ok.mp hk
    cases hk
    cases e : f.shape.kinds[i / 2]? with
    | none => rw [e] at hx; cases hx
    | some y =>
      rw [e] at hx; cases hx
      have i32 : i / 2 < 16 := by rw [← k16]; exact (List.getElem?_eq_some_iff.mp e).1
      have := List.any_eq_false.mp said i (List.mem_range.mpr (by omega))
      simp [e] at this
  · rw [ite_eq_right each] at hk said
    by_cases all : f.shape.how = ALL
    · rw [ite_eq_left all] at hk said
      cases e : f.shape.kinds[0]? with
      | none => rw [e] at hk; cases hk
      | some y =>
        rw [e] at hk; cases hk
        have : 0 < f.n := by omega
        simp [e, this] at said
    · rw [ite_eq_right all] at said; cases said

theorem refsFrom_length {b : Bytes} {w : Words} {f : Found} {id width : Nat} {cs : Bytes} {i p : Nat} {l : List Ref} (h : refsFrom b w f id width i cs p = ok l) : l.length = cs.length := by
  induction cs generalizing i p l with
  | nil => cases h; rfl
  | cons c cs ih =>
    rw [refsFrom] at h
    obtain ⟨⟨r, q⟩, -, h⟩ := then_ok.mp h
    obtain ⟨l', h2, h⟩ := then_ok.mp h
    cases h
    simp [ih h2]

/-- **What `References::one_by_one_from` does for any row of such a piece, from whichever reference on it's asked:** it doesn't panic, also from behind the last one on, and gives the same ones as from the first one on. -/
theorem refsOn_is {b : Bytes} {w : Words} {rows : Nat} {shapes : List Shape} {fars : List (List Nat)} {S : Nat → Counted} {says cs : Bytes} {p0 controls end_ width : Nat} (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {f : Found} (k16 : f.shape.kinds.length = 16) (kinds : ∀ j, j < f.n → f.kinds + j < b.length) (hf : f.first + f.n ≤ (S rows).refs)
    (hn : 0 < f.n → f.numbers = numbersAt controls (S rows).refs width cs f.first) (id from_ : Nat) :
    Calm (refsOn b w f id from_) ∧ ∀ l, refsAll b w f id = ok l → refsOn b w f id from_ = ok (l.drop from_) := by
  have rf := h.refs
  have get2 : w.get 2 = ok controls := by have := h.heads.get (j := 2) rfl; rwa [Nat.zero_add] at this
  have get4 : w.get 4 = ok width := by have := h.heads.get (j := 4) rfl; rwa [Nat.zero_add] at this
  have sub := h.stands.sub (i := f.first) (n := f.n) (by omega)
  have ln : ((cs.drop f.first).take f.n).length = f.n := by simp; omega
  have c := sub.cut
  rw [ln] at c
  unfold refsOn refsAll
  simp only [get2, get4, ok_then, c]
  by_cases behind : from_ < f.n
  · -- each control byte of the value's, and where the next one's number begins
    have one : ∀ j (c : UInt8), ((cs.drop f.first).take f.n)[j]? = some c → Calm (refRead b w f id j c.toNat (numbersAt controls (S rows).refs width cs (f.first + j)) width) ∧
        ∀ x p, refRead b w f id j c.toNat (numbersAt controls (S rows).refs width cs (f.first + j)) width = ok (x, p) → p = numbersAt controls (S rows).refs width cs (f.first + j + 1) := fun j c hc => by
      have hj : j < f.n := by have := (List.getElem?_eq_some_iff.mp hc).1; omega
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at hc
      exact refRead_ok h k16 (kinds j hj) hc
    have at_ : (if from_ > 0 ∧ from_ < f.n then refNumber b w f from_ else ok f.numbers) = ok (numbersAt controls (S rows).refs width cs (f.first + from_)) := by
      by_cases z : from_ = 0
      · subst z; rw [ite_eq_right (by omega), Nat.add_zero, hn (by omega)]
      · rw [ite_eq_left (by omega)]
        exact refNumber_is h behind hf (hn (by omega))
    rw [at_]
    simp only [ok_then]
    refine ⟨refsFrom_calm (fun j => numbersAt controls (S rows).refs width cs (f.first + j)) _ from_ fun j c hc => ?_, fun l all => ?_⟩
    · rw [List.getElem?_drop] at hc
      exact one (from_ + j) c hc
    · rw [hn (by omega)] at all
      have := refsFrom_drop (fun j => numbersAt controls (S rows).refs width cs (f.first + j)) from_ _ 0 l (fun j c hc x p e => by
        rw [Nat.zero_add] at e ⊢
        exact (one j c hc).2 x p e) all
      simpa using this
  · -- behind the last one there's none, and nobody asks where its number would begin
    rw [ite_eq_right (by omega), List.drop_eq_nil_of_le (by omega)]
    simp only [ok_then, refsFrom]
    exact ⟨calm_ok _, fun l all => by rw [List.drop_eq_nil_of_le (by rw [refsFrom_length all]; omega)]⟩

/-- **Whatever the bytes of a piece are that `Values::work` has let pass:** each of its rows is a value, and each of that one's references is one, or none, by itself or one after the other, from whichever on they're asked for
(`refsOn`), also from behind the last one. There's no panic. And from whichever on they're the same ones. `shapes` are the front's: each has sixteen bytes of kinds. -/
theorem valueRow_ok {b : Bytes} {w : Words} {rows : Nat} {shapes : List Shape} {fars : List (List Nat)} {S : Nat → Counted} {says cs : Bytes} {p0 controls end_ width : Nat} (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width)
    (hb : b.length < 2 ^ 32 + 16) (top : (S rows).objects < 2 ^ 32) (h16 : ∀ s ∈ shapes, s.kinds.length = 16) {i : Nat} (hi : i < rows) :
    ∃ f, valueRow b shapes w i = ok f ∧ f.shape.kinds.length = 16 ∧ ∀ id, (∀ j, Calm (refGet b w f id j)) ∧ ∀ from_, Calm (refsOn b w f id from_) ∧ ∀ l, refsAll b w f id = ok l → refsOn b w f id from_ = ok (l.drop from_) := by
  obtain ⟨c, sh, r, sc, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.row_is hi
  have row := valueRow_is h hb top hi h1 h2
  have k16 := h16 sh (Counted.read_shape h2)
  have ends := h.ends
  have kinds := h.kinds
  have refs := h.refs
  refine ⟨_, row, k16, fun id => ⟨fun j => ?_, fun from_ => ?_⟩⟩
  · by_cases hj : j < r
    · obtain ⟨c', c1, c2⟩ := refGet_is h (f := ⟨sh, r, (S i).refs, if r = 0 then 0 else numbersAt controls (S rows).refs width cs (S i).refs, (S rows).counts + (S i).mixed, (b.drop (controls + (S rows).refs + (lengthsOf width cs).sum + (S i).scalars)).take sc⟩)
        (id := id) (j := j) hj h6 (ite_eq_right (by omega))
      rw [c2]
      exact calm_then (refRead_ok h k16 (by simp only; omega) c1).1 fun _ _ => calm_ok _
    · unfold refGet
      rw [ite_eq_left (by simp only; omega)]
      exact calm_no
  · exact refsOn_is h k16 (fun j hj => by simp only at hj ⊢; omega) h6 (fun some_ => ite_eq_right (by simp only at some_; omega)) id from_

end RowsOfAFile

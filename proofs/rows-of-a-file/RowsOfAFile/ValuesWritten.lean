import RowsOfAFile.ValuesRef

/-!
# Values: whoever reads what was written gets the same
-/

namespace RowsOfAFile

open Out

/-! ## A reference -/

/-- What the row `r` can refer to: a value before it, a boxed scalar of 63 bits, a row of another table. -/
def Ref.Fits (r : Nat) : Ref → Prop
  | scalar v => v < 2 ^ 63
  | value v | nat v => v < r
  | name n | level n | expr n | str n => n < 2 ^ 32

theorem most_is : most 0 = 15 ∧ most 1 = 4095 ∧ most 2 = 1048575 := by decide

theorem moreOf_is {v : Nat} (h : v ≤ most 2) : moreOf v ≤ 2 ∧ v < 2 ^ (4 + 8 * moreOf v) := by
  obtain ⟨h0, h1, h2⟩ := most_is
  rw [h2] at h
  unfold moreOf
  rw [h0, h1]
  split
  · exact ⟨by decide, by simp; omega⟩
  · split
    · exact ⟨by decide, by simp; omega⟩
    · exact ⟨by decide, by simp; omega⟩

theorem valueWidth_fits {n : Nat} (h : n ≤ 2 ^ 28) : n ≤ 2 ^ (4 + 8 * valueWidth n) := by
  unfold valueWidth
  split <;> split <;> simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] at * <;> omega

theorem refControl_is {c v m : Nat} (hc : c < 4) (hv : v >>> (8 * m) < 16) : howOf (refControl (c, v, m)).toNat = c ∧ (refControl (c, v, m)).toNat &&& 15 = v >>> (8 * m) := by
  have key : ∀ a : Fin 4, ∀ h : Fin 16, howOf (UInt8.ofNat (a.val <<< 4 ||| h.val % 256)).toNat = a.val ∧ (UInt8.ofNat (a.val <<< 4 ||| h.val % 256)).toNat &&& 15 = h.val := by decide
  exact key ⟨c, hc⟩ ⟨_, hv⟩

/-- The bytes behind the control byte and the four bits in it are the number. -/
theorem number_back {v m : Nat} (h : v < 2 ^ (4 + 8 * m)) : v >>> (8 * m) < 16 ∧ v % 256 ^ m ||| (v >>> (8 * m)) <<< (8 * m) = v := by
  have e : 256 ^ m = 2 ^ (8 * m) := by rw [Nat.pow_mul]
  have p : 0 < 2 ^ (8 * m) := Nat.pow_pos (by decide)
  rw [Nat.pow_add] at h
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa using h), ?_⟩
  have := Nat.mod_add_div v (2 ^ (8 * m))
  rw [e, or_shift (Nat.mod_lt _ p), Nat.mul_comm (v / _)]
  exact this

theorem refOf_is {x : Ref} {r : Nat} (h : x.Fits r) (hr : r ≤ 2 ^ 32) : refOf x.kind x.number = some x := by
  cases x with
  | scalar v => unfold refOf; exact (ite_eq_left rfl).trans (ite_eq_left h)
  | value v => simp only [Ref.Fits] at h; simp [refOf, Ref.kind, Ref.number]; omega
  | nat v => simp only [Ref.Fits] at h; simp [refOf, Ref.kind, Ref.number]; omega
  | name v => simp only [Ref.Fits] at h; simp [refOf, Ref.kind, Ref.number]; omega
  | level v => simp only [Ref.Fits] at h; simp [refOf, Ref.kind, Ref.number]; omega
  | expr v => simp only [Ref.Fits] at h; simp [refOf, Ref.kind, Ref.number]; omega
  | str v => simp only [Ref.Fits] at h; simp [refOf, Ref.kind, Ref.number]; omega

theorem kind_lt (x : Ref) : x.kind < 7 := by cases x <;> simp [Ref.kind]

/-- What's said of a reference: as it is, or as a far one. -/
theorem refRowOf_is (r : Nat) (x : Ref) : (refRowOf r x).kind = x.kind ∧
    ((refRowOf r x = ⟨x.kind, x.number, true⟩) ∨ ∃ h, x.here r = some h ∧ h ≤ most 2 ∧ refRowOf r x = ⟨x.kind, h, false⟩) := by
  unfold refRowOf
  cases e : x.here r with
  | none => exact ⟨rfl, .inl rfl⟩
  | some h =>
    simp only
    split
    · next l => exact ⟨rfl, .inr ⟨h, rfl, l, rfl⟩⟩
    · exact ⟨rfl, .inl rfl⟩

section
variable {b : Bytes} {w : Words} {rows : Nat} {shapes : List Shape} {fars : List (List Nat)} {S : Nat → Counted} {says cs : Bytes} {p0 controls end_ width : Nat}

/-- **A reference that was written is the one that's read.** -/
theorem refRead_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {f : Found} {x : Ref} {far : Nat → List Nat} {id i p : Nat} (fits : x.Fits id) (hid : id ≤ 2 ^ 32) (hkind : refKind b f i = ok x.kind)
    (hf : fars[x.kind]? = some (far x.kind)) (hin : (refRowOf id x).isFar = true → x.number ∈ far x.kind) (hfar : (far x.kind).length ≤ 2 ^ (4 + 8 * width))
    (st : Stands b p (refBytes (saidOf far width (refRowOf id x)))) (hp : p + 8 ≤ b.length) :
    refRead b w f id i (refControl (saidOf far width (refRowOf id x))).toNat p width = ok (x, p + (refBytes (saidOf far width (refRowOf id x))).length) := by
  have hw : 1 ≤ width ∧ width ≤ 3 := by rw [h.width_is]; exact valueWidth_is _
  have k8 : x.kind < 8 := by have := kind_lt x; omega
  -- the number that's said, however it is
  have said : ∀ c v m : Nat, c < 4 → m ≤ 3 → long4 width c = m → v < 2 ^ (4 + 8 * m) → Stands b p (bytes m v) → howOf (refControl (c, v, m)).toNat = c ∧
      ∃ word, wordAt b p = ok word ∧ word &&& lowest m ||| ((refControl (c, v, m)).toNat &&& 15) <<< (8 * m) = v := by
    intro c v m hc hm _ hv st
    obtain ⟨n1, n2⟩ := number_back hv
    obtain ⟨k1, k2⟩ := refControl_is hc n1
    refine ⟨k1, ?_⟩
    obtain ⟨word, w1, w2⟩ := st.word hp (by simp; omega)
    refine ⟨word, w1, ?_⟩
    have e : word &&& lowest m = v % 256 ^ m := by
      have := nextBytes_is (w := word) hm
      have := congrArg Prod.fst this
      simp only [nextBytes] at this
      rw [this]
      unfold Begins at w2
      rwa [length_bytes, le_bytes] at w2
    rw [e, k2, n2]
  obtain ⟨-, row⟩ := refRowOf_is id x
  unfold refRead
  rw [hkind]
  simp only [ok_then]
  rcases row with e | ⟨here, e1, e2, e⟩
  · -- a far one
    rw [e] at hin st ⊢
    have mem := hin rfl
    obtain ⟨pl, at_⟩ := place_is mem
    simp only [saidOf, ↓reduceIte, refBytes] at st ⊢
    obtain ⟨s1, word, s2, s3⟩ := said 3 (place (far x.kind) x.number) width (by decide) hw.2 rfl (by omega) st
    rw [s1, s2]
    simp only [ok_then]
    rw [show long4 width 3 = width from rfl, s3]
    simp only [↓reduceIte, refFar_is h k8 hf at_]
    simp only [ok_then, refOf_is fits hid, of_some, length_bytes]
  · -- one that's said as it is
    rw [e] at st ⊢
    simp only [saidOf, Bool.false_eq_true, ↓reduceIte, refBytes] at st ⊢
    obtain ⟨m1, m2⟩ := moreOf_is e2
    have l4 : long4 width (moreOf here) = moreOf here := by
      have : moreOf here = 0 ∨ moreOf here = 1 ∨ moreOf here = 2 := by omega
      rcases this with q | q | q <;> rw [q] <;> rfl
    obtain ⟨s1, word, s2, s3⟩ := said (moreOf here) here (moreOf here) (by omega) (by omega) l4 m2 st
    rw [s1, s2]
    simp only [ok_then]
    rw [l4, s3, ite_eq_right (by omega)]
    have last : (if x.kind = 1 ∨ x.kind = 6 then (if here + 1 > id then no else ok (id - (here + 1))) else ok here) = ok x.number := by
      cases x with
      | value v => simp only [Ref.here, Option.some.injEq] at e1; simp only [Ref.Fits] at fits; simp only [Ref.kind, Ref.number, true_or, ↓reduceIte]; rw [ite_eq_right (by omega)]; congr 1; omega
      | nat v => simp only [Ref.here, Option.some.injEq] at e1; simp only [Ref.Fits] at fits; simp only [Ref.kind, Ref.number, or_true, ↓reduceIte]; rw [ite_eq_right (by omega)]; congr 1; omega
      | scalar v => simp only [Ref.here, Option.some.injEq] at e1; subst e1; simp [Ref.kind, Ref.number]
      | level v => simp only [Ref.here, Option.some.injEq] at e1; subst e1; simp [Ref.kind, Ref.number]
      | name v => simp [Ref.here] at e1
      | expr v => simp [Ref.here] at e1
      | str v => simp [Ref.here] at e1
    rw [last]
    simp only [ok_then, refOf_is fits hid, of_some, length_bytes]

end

/-! ## Shapes -/

theorem pack2_at {l : List Nat} {j k : Nat} (h : ∀ x ∈ l, x < 16) (hj : l[j]? = some k) : ∃ y, (pack2 l)[j / 2]? = some y ∧ y >>> (4 * (j % 2)) &&& 15 = k := by
  have two : ∀ a b : Fin 16, (a.val ||| b.val <<< 4) >>> 0 &&& 15 = a.val ∧ (a.val ||| b.val <<< 4) >>> 4 &&& 15 = b.val ∧ a.val >>> 0 &&& 15 = a.val := by decide
  induction l using pack2.induct generalizing j with
  | case1 => simp at hj
  | case2 a =>
    cases j with
    | zero => simp at hj; subst hj; exact ⟨a, rfl, (two ⟨a, h a (by simp)⟩ 0).2.2⟩
    | succ j => simp at hj
  | case3 a b l ih =>
    obtain ⟨t1, t2, -⟩ := two ⟨a, h a (by simp)⟩ ⟨b, h b (by simp)⟩
    match j with
    | 0 => simp at hj; subst hj; exact ⟨_, rfl, t1⟩
    | 1 => simp at hj; subst hj; exact ⟨_, rfl, t2⟩
    | j + 2 =>
      obtain ⟨y, h1, h2⟩ := ih (j := j) (fun x hx => h x (by simp [hx])) (by simpa using hj)
      refine ⟨y, ?_, ?_⟩
      · rw [show (j + 2) / 2 = j / 2 + 1 by omega, pack2, List.getElem?_cons_succ, h1]
      · rw [show (j + 2) % 2 = j % 2 by omega, h2]

theorem kindsOf_at {l : List Nat} {j k : Nat} (h : ∀ x ∈ l, x < 16) (hj : l[j]? = some k) : ∃ y, (kindsOf l)[j / 2]? = some y ∧ y >>> (4 * (j % 2)) &&& 15 = k := by
  obtain ⟨y, h1, h2⟩ := pack2_at h hj
  exact ⟨y, by rw [kindsOf, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1], h2⟩

theorem length_pack2 (l : List Nat) : (pack2 l).length = (l.length + 1) / 2 := by
  induction l using pack2.induct with
  | case1 => rfl
  | case2 => simp [pack2]
  | case3 a b l ih => simp only [pack2, List.length_cons, ih]; omega

theorem length_kindsOf {l : List Nat} (h : l.length ≤ 32) : (kindsOf l).length = 16 := by
  simp only [kindsOf, List.length_append, List.length_replicate, length_pack2]; omega

/-- What a value can be that has the row `r`: what it refers to comes before it, and it has parts of the sort that its kind has. -/
structure Value.Fits (v : Value) (r : Nat) : Prop where
  refs : ∀ x ∈ v.refs, x.Fits r
  whole : v.Whole

theorem small_is (n : Nat) : small n = GIVEN ∨ small n = n := by unfold small; split <;> simp

/-- **A value's shape says its kind and its tag, how many references and scalars it has, unless the row says so, and of which kind each reference is, unless the piece does.** -/
theorem shapeOf_is {v : Value} {r : Nat} (h : v.Fits r) : (shapeOf v).kind = v.kind ∧ (shapeOf v).tag = v.tag ∧ ((shapeOf v).refs = GIVEN ∨ (shapeOf v).refs = v.refs.length) ∧
    ((shapeOf v).scalars = GIVEN ∨ (shapeOf v).scalars = v.scalars.length) ∧ (shapeOf v).kinds.length = 16 ∧
    (((shapeOf v).how = EACH ∧ ∀ j x, v.refs[j]? = some x → ∃ y, (shapeOf v).kinds[j / 2]? = some y ∧ y >>> (4 * (j % 2)) &&& 15 = x.kind) ∨
      ((shapeOf v).how = ALL ∧ ∃ y, (shapeOf v).kinds[0]? = some y ∧ ∀ x ∈ v.refs, y &&& 15 = x.kind) ∨ (shapeOf v).how = MIXED) := by
  have k16 : ∀ x ∈ v.refs.map Ref.kind, x < 16 := by
    intro x hx
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
    have := kind_lt f; omega
  unfold shapeOf
  split
  · split
    · next h1 h2 =>
      refine ⟨rfl, rfl, .inr rfl, small_is _, length_kindsOf (by simpa [KINDS] using h2), .inl ⟨rfl, fun j x hj => ?_⟩⟩
      exact kindsOf_at k16 (by simp [hj])
    · exact ⟨rfl, rfl, .inl rfl, small_is _, length_kindsOf (by simp), .inr (.inr rfl)⟩
  · next h1 =>
    split
    · next h2 =>
      split
      · next h3 =>
        have f7 : firstKind v.refs < 16 := by
          cases v.refs with
          | nil => decide
          | cons f l => have := kind_lt f; simp only [firstKind]; omega
        refine ⟨rfl, rfl, .inl rfl, .inr (by rw [h.whole.1 h2]; rfl), length_kindsOf (by simp), .inr (.inl ⟨rfl, _, rfl, fun x hx => ?_⟩)⟩
        rw [List.all_eq_true] at h3
        have := h3 x hx
        rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, and_low, Nat.mod_eq_of_lt f7]
        exact (by simpa using this : x.kind = firstKind v.refs).symm
      · exact ⟨rfl, rfl, .inl rfl, .inr (by rw [h.whole.1 h2]; rfl), length_kindsOf (by simp), .inr (.inr rfl)⟩
    · next h2 =>
      have e := h.whole.2 (fun e => h1 (.inl e)) (fun e => h1 (.inr e)) h2
      exact ⟨rfl, rfl, .inr (by rw [e]; rfl), .inl rfl, length_kindsOf (by simp), .inl ⟨rfl, fun j x hj => by rw [e] at hj; simp at hj⟩⟩

/-! ## The counts of a row -/

theorem length_ownKinds (v : Value) : (ownKinds v).length = if (shapeOf v).how = MIXED then v.refs.length else 0 := by
  unfold ownKinds; split <;> simp

/-- **What a row says of its shape and its counts is what's read.** -/
theorem read_written {b : Bytes} {shapes : List Shape} {v : Value} {r : Nat} {a : Counted} (h : v.Fits r) (mem : shapeOf v ∈ shapes) (few : shapes.length ≤ 2 ^ 32) (st : Stands b a.counts (countsOf shapes v))
    (hp : a.counts + (countsOf shapes v).length + 8 ≤ b.length) (hr : v.refs.length ≤ b.length) (hs : v.scalars.length ≤ b.length) (hb : b.length < 2 ^ 32 + 16) (ha : a.refs < 2 ^ 33 ∧ a.scalars < 2 ^ 33 ∧ a.objects < 2 ^ 47) :
    a.read b shapes (UInt8.ofNat (min (shapes.idxOf (shapeOf v)) RARE)).toNat = ok (shapeOf v, v.refs.length, v.scalars.length,
      ⟨a.counts + (countsOf shapes v).length, a.refs + v.refs.length, a.mixed + (ownKinds v).length, a.scalars + v.scalars.length, a.objects + v.words⟩) := by
  have i1 : shapes.idxOf (shapeOf v) < shapes.length := List.idxOf_lt_length_iff.mpr mem
  have i2 : shapes[shapes.idxOf (shapeOf v)]? = some (shapeOf v) := by rw [List.getElem?_eq_getElem i1]; simp
  generalize hk : shapes.idxOf (shapeOf v) = k at *
  have byte : (UInt8.ofNat (min k RARE)).toNat = min k RARE := by rw [ofNat_is]; unfold RARE; omega
  obtain ⟨s0, -, s1, s2, -, -⟩ := shapeOf_is h
  rw [byte]
  unfold countsOf at st hp ⊢
  rw [hk] at st hp ⊢
  -- a count that the row says, or the shape
  have count : ∀ {n m p : Nat}, (n = GIVEN ∨ n = m) → m ≤ b.length → Stands b p (if n = GIVEN then putNumber m else []) → p + (if n = GIVEN then putNumber m else []).length + 8 ≤ b.length →
      given b n p = ok (m, p + (if n = GIVEN then putNumber m else []).length) := by
    intro n m p e hm st hp
    unfold given
    split at st
    · next g =>
      simp only [g, ↓reduceIte] at hp ⊢
      exact readCount_put st (by omega) hm (by omega)
    · next g =>
      simp only [g, ↓reduceIte]
      rw [e.resolve_left g]; simp
  obtain ⟨st1, st3⟩ := st.split
  obtain ⟨st1, st2⟩ := st1.split
  simp only [List.length_append] at hp st3 ⊢
  have first : (if min k RARE = RARE then readNumber b a.counts else ok (min k RARE, a.counts)) = ok (k, a.counts + (if k ≥ RARE then putNumber k else []).length) := by
    by_cases g : k ≥ RARE
    · rw [ite_eq_left (by omega)]
      simp only [g, ↓reduceIte] at st1 hp ⊢
      exact readNumber_put st1 (by omega) (by omega)
    · rw [ite_eq_right (by omega)]
      simp only [g, ↓reduceIte]
      rw [Nat.min_eq_left (by omega)]; simp
  unfold Counted.read
  rw [first]
  simp only [ok_then, i2, of_some]
  rw [count s1 hr st2 (by omega)]
  simp only [ok_then]
  rw [count s2 hs (by rwa [Nat.add_assoc]) (by omega)]
  simp only [ok_then]
  have room : a.objects + objectWords (shapeOf v).kind v.refs.length v.scalars.length < 2 ^ 64 := by
    unfold objectWords; split <;> omega
  rw [show (decide (a.refs + v.refs.length < 2 ^ 64 ∧ a.scalars + v.scalars.length < 2 ^ 64)) = true from decide_eq_true ⟨by omega, by omega⟩, Nat.min_eq_left (a := a.objects + objectWords (shapeOf v).kind v.refs.length v.scalars.length) (by omega)]
  simp only [when_true, ok_then, length_ownKinds]
  congr 5
  · omega
  · split <;> simp
  · rw [s0]; rfl

/-- How much the first `j` values have, whose counts begin at `p`. -/
def wrote (shapes : List Shape) (p : Nat) (vs : List Value) (j : Nat) : Counted :=
  ⟨p + ((vs.take j).map (countsOf shapes)).flatten.length, ((vs.take j).map fun v => v.refs.length).sum, ((vs.take j).map fun v => (ownKinds v).length).sum, ((vs.take j).map fun v => v.scalars.length).sum, ((vs.take j).map Value.words).sum⟩

theorem sum_take_add {α : Type} {l : List α} {f : α → Nat} {i : Nat} {a : α} (h : l[i]? = some a) : ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f a := by
  rw [List.take_add_one, h]; simp

theorem sum_take_map_le {α : Type} (l : List α) (f : α → Nat) (i : Nat) : ((l.take i).map f).sum ≤ (l.map f).sum := by
  rw [List.map_take]; exact sum_take_le _ _

theorem length_flatten_map {α : Type} (l : List α) (f : α → Bytes) : ((l.map f).flatten).length = (l.map fun a => (f a).length).sum := by
  rw [List.length_flatten, List.map_map]; rfl

/-- The far numbers and their counts, as they're written, are read. -/
theorem farCounts_put {b : Bytes} {far : Nat → List Nat} (m k p : Nat) (st : Stands b p ((List.range' k m).map fun k => putNumber (far k).length).flatten) (hl : ∀ k, (far k).length ≤ b.length) (hb : b.length < 2 ^ 32 + 16)
    (hp : p + ((List.range' k m).map fun k => putNumber (far k).length).flatten.length + 8 ≤ b.length) :
    farCounts b m p = ok ((List.range' k m).map fun k => (far k).length, p + ((List.range' k m).map fun k => putNumber (far k).length).flatten.length) := by
  induction m generalizing k p with
  | zero => simp [farCounts]
  | succ m ih =>
    simp only [List.range'_succ, List.map_cons, List.flatten_cons, List.length_append] at st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    have := hl k
    rw [farCounts, readCount_put st1 (by omega) (hl k) (by omega)]
    simp only [ok_then]
    rw [ih (k + 1) _ st2 (by omega)]
    simp only [ok_then, Nat.add_assoc]

theorem parseFars_put {b : Bytes} {far : Nat → List Nat} (m k p : Nat) (st : Stands b p ((List.range' k m).map fun k => putAll (ofKind k) (far k)).flatten) (hr : ∀ k, Rising (far k)) (hl : ∀ k, ∀ x ∈ far k, x < farLimit k)
    (hp : p + ((List.range' k m).map fun k => putAll (ofKind k) (far k)).flatten.length + 16 ≤ b.length) :
    parseFars b k ((List.range' k m).map fun k => (far k).length) p = ok ((List.range' k m).map far, p + ((List.range' k m).map fun k => putAll (ofKind k) (far k)).flatten.length) := by
  induction m generalizing k p with
  | zero => simp [parseFars]
  | succ m ih =>
    simp only [List.range'_succ, List.map_cons, List.flatten_cons, List.length_append] at st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    have one : farPiece b k p (far k).length = ok (far k, p + (putAll (ofKind k) (far k)).length) := by
      have lim := hl k
      unfold farPiece
      unfold ofKind at st1 hp ⊢
      unfold farLimit at lim
      split
      · next z => simp only [z, ↓reduceIte] at st1 hp lim ⊢; exact far64_is (hr 0) lim st1 (by unfold SPARE; omega)
      · next z => simp only [z, ↓reduceIte] at st1 hp lim ⊢; exact far32_is (hr k) lim st1 (by unfold SPARE; omega)
    rw [parseFars, one]
    simp only [ok_then]
    rw [ih (k + 1) _ st2 (by omega)]
    simp only [ok_then, Nat.add_assoc]

end RowsOfAFile

import RowsOfAFile.ValuesRead

/-!
# A value, and its references, of a piece that `Values::work` has let pass
-/

namespace RowsOfAFile

open Out

/-- How much the rows before one have only goes up: of their objects' words, too, which are no more than a number can say from the first row on. -/
def Counted.Le (a b : Counted) : Prop := a.counts ≤ b.counts ∧ a.refs ≤ b.refs ∧ a.mixed ≤ b.mixed ∧ a.scalars ≤ b.scalars ∧ a.objects ≤ b.objects

theorem Runs.few {b : Bytes} {shapes : List Shape} {S : Nat → Counted} {says : Bytes} (h : Runs b shapes S 0 says) (s0 : (S 0).objects < 2 ^ 64) {j : Nat} (hj : j ≤ says.length) : (S j).objects < 2 ^ 64 := by
  cases j with
  | zero => exact s0
  | succ j =>
    obtain ⟨c, sh, r, sc, -, h1⟩ := h j (by omega)
    rw [Nat.zero_add] at h1
    obtain ⟨-, -, -, -, k⟩ := (Counted.read_ok _ _ _ _).2 _ _ _ _ h1
    omega

theorem Runs.up {b : Bytes} {shapes : List Shape} {S : Nat → Counted} {says : Bytes} (h : Runs b shapes S 0 says) (s0 : (S 0).objects < 2 ^ 64) {i j : Nat} (hij : i ≤ j) (hj : j ≤ says.length) : (S i).Le (S j) := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨h1, h2, h3, h4, h6⟩ := ih (by omega) (by omega)
      obtain ⟨c, sh, r, sc, -, h5⟩ := h j (by omega)
      rw [Nat.zero_add] at h5
      obtain ⟨k1, k2, k3, k4, k5⟩ := (Counted.read_ok _ _ _ _).2 _ _ _ _ h5
      have few := h.few s0 (j := j) (by omega)
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rw [k3]; split <;> omega

/-- The loop in `Values::row` goes on over the rows as `Values::work` did. -/
theorem overRows_is {b : Bytes} {shapes : List Shape} {S : Nat → Counted} {says : Bytes} {p : Nat} (h : Runs b shapes S 0 says) (st : Stands b p says) (n i : Nat) (hn : i + n ≤ says.length) :
    overRows b shapes n (p + i) (S i) = ok (S (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c, sh, r, sc, h1, h2⟩ := h i (by omega)
    rw [Nat.zero_add] at h2
    have h3 : b[p + i]? = some c := by rw [(stands_iff.mp st).2 i (by omega), h1]
    rw [overRows, byteAt_is h3]
    simp only [ok_then]
    rw [h2]
    simp only [ok_then]
    rw [show p + i + 1 = p + (i + 1) by omega, ih (i + 1) (by omega), show i + 1 + n = i + (n + 1) by omega]

/-- Where the numbers of the reference `k` of the piece begin. -/
def numbersAt (controls refs width : Nat) (cs : Bytes) (k : Nat) : Nat := controls + refs + ((lengthsOf width cs).take k).sum

/-- `long` from a multiple of 16 on, or from wherever a row's references begin: what the references between the two have. -/
theorem long_between {b cs : Bytes} {controls width m k : Nat} (st : Stands b controls cs) (hb : controls + cs.length + 16 ≤ b.length) (hw : width ≤ 3) (h1 : m ≤ k) (h2 : k ≤ m + 16) (h3 : k ≤ cs.length) :
    ∃ v, long (b.drop (controls + m)) (k - m) width = ok v ∧ ((lengthsOf width cs).take m).sum + v = ((lengthsOf width cs).take k).sum := by
  refine ⟨_, long_is hw (by omega) (by rw [List.length_drop]; omega), ?_⟩
  have e : (b.drop (controls + m)).take (k - m) = (cs.drop m).take (k - m) := by
    have := st.drop
    conv => rhs; rw [← this]
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [e]
  have : (lengthsOf width cs).take k = (lengthsOf width cs).take m ++ lengthsOf width ((cs.drop m).take (k - m)) := by
    conv => lhs; rw [show k = m + (k - m) by omega, List.take_add]
    simp only [lengthsOf, List.map_take, List.map_drop]
  rw [this, List.sum_append]

section
variable {b : Bytes} {w : Words} {rows : Nat} {shapes : List Shape} {fars : List (List Nat)} {S : Nat → Counted} {says cs : Bytes} {p0 controls end_ width : Nat}

/-- Before the first row there's nothing. -/
theorem ValueWorked.none_yet (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) : (S 0).objects < 2 ^ 64 := by
  rw [h.start]; exact Nat.two_pow_pos 64

/-- What there is of the row `i` in the piece. -/
theorem ValueWorked.row_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {i : Nat} (hi : i < rows) :
    ∃ c sh r sc, says[i]? = some c ∧ (S i).read b shapes c.toNat = ok (sh, r, sc, S (i + 1)) ∧ (S (i + 1)).refs = (S i).refs + r ∧ (S (i + 1)).scalars = (S i).scalars + sc ∧
      (S (i + 1)).mixed = (if sh.how = MIXED then (S i).mixed + r else (S i).mixed) ∧ (S i).refs + r ≤ (S rows).refs ∧ (S i).scalars + sc ≤ (S rows).scalars ∧ (S i).mixed ≤ (S rows).mixed ∧ (S i).counts ≤ (S rows).counts := by
  obtain ⟨c, sh, r, sc, h1, h2⟩ := h.runs i (by rw [h.count]; exact hi)
  rw [Nat.zero_add] at h2
  obtain ⟨k1, k2, k3, k4, -⟩ := (Counted.read_ok _ _ _ _).2 _ _ _ _ h2
  obtain ⟨u1, u2, u3, u4, -⟩ := h.runs.up h.none_yet (i := i + 1) (j := rows) hi (by rw [h.count]; exact Nat.le_refl _)
  obtain ⟨v1, v2, v3, v4, -⟩ := h.runs.up h.none_yet (i := i) (j := rows) (by omega) (by rw [h.count]; exact Nat.le_refl _)
  exact ⟨c, sh, r, sc, h1, h2, k1, k2, k3, by omega, by omega, v3, v1⟩

/-- **What `Values::before` comes to:** how much the rows before the row have. (`top`: all objects of the piece have fewer words than 2^32, as the front says how many they have.) -/
theorem valuesBefore_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) (hb : b.length < 2 ^ 32 + 16) (top : (S rows).objects < 2 ^ 32) {i : Nat} (hi : i < rows) : valuesBefore b shapes w i = ok (S i) := by
  have ends := h.ends
  have kinds := h.kinds
  have h0 : w.get 0 = ok p0 := by have := h.heads.get (j := 0) rfl; rwa [Nat.zero_add] at this
  have known := h.counted (i / 8 * 8) (Nat.zero_le _) (by omega) (by omega)
  rw [show i / 8 * 8 / 8 = i / 8 by omega] at known
  obtain ⟨u1, u2, u3, u4, u5⟩ := h.runs.up h.none_yet (i := i / 8 * 8) (j := rows) (by omega) (by rw [h.count]; exact Nat.le_refl _)
  have m1 : (S (i / 8 * 8)).counts % 2 ^ 32 = (S (i / 8 * 8)).counts := Nat.mod_eq_of_lt (by omega)
  have m2 : (S (i / 8 * 8)).refs % 2 ^ 32 = (S (i / 8 * 8)).refs := Nat.mod_eq_of_lt (by omega)
  have m3 : (S (i / 8 * 8)).mixed % 2 ^ 32 = (S (i / 8 * 8)).mixed := Nat.mod_eq_of_lt (by omega)
  have m4 : (S (i / 8 * 8)).scalars % 2 ^ 32 = (S (i / 8 * 8)).scalars := Nat.mod_eq_of_lt (by omega)
  have m5 : (S (i / 8 * 8)).objects % 2 ^ 32 = (S (i / 8 * 8)).objects := Nat.mod_eq_of_lt (by omega)
  simp only [List.map_cons, List.map_nil, m1, m2, m3, m4, m5] at known
  have k0 := known.get (j := 0) rfl
  have k1 := known.get (j := 1) rfl
  have k2 := known.get (j := 2) rfl
  have k3 := known.get (j := 3) rfl
  have k4 := known.get (j := 4) rfl
  rw [Nat.add_zero] at k0
  unfold valuesBefore
  simp only [k0, k1, k2, k3, k4, ok_then, h0]
  have over := overRows_is h.runs h.shapes_ (i % 8) (i / 8 * 8) (by have := h.count; omega)
  rw [show i / 8 * 8 + i % 8 = i by omega] at over
  rw [show (Counted.mk (S (i / 8 * 8)).counts (S (i / 8 * 8)).refs (S (i / 8 * 8)).mixed (S (i / 8 * 8)).scalars (S (i / 8 * 8)).objects) = S (i / 8 * 8) from rfl, over]

/-- **What `Values::row` finds.** -/
theorem valueRow_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) (hb : b.length < 2 ^ 32 + 16) (top : (S rows).objects < 2 ^ 32) {i : Nat} (hi : i < rows) {c : UInt8} {sh : Shape} {r sc : Nat} (hc : says[i]? = some c)
    (hr : (S i).read b shapes c.toNat = ok (sh, r, sc, S (i + 1))) :
    valueRow b shapes w i = ok ⟨sh, r, (S i).refs, if r = 0 then 0 else numbersAt controls (S rows).refs width cs (S i).refs, (S rows).counts + (S i).mixed,
      (b.drop (controls + (S rows).refs + (lengthsOf width cs).sum + (S i).scalars)).take sc⟩ := by
  have hw : 1 ≤ width ∧ width ≤ 3 := by rw [h.width_is]; exact valueWidth_is _
  have ends := h.ends
  have kinds := h.kinds
  obtain ⟨c', sh', r', sc', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.row_is hi
  rw [hc] at g1; cases g1
  rw [hr] at g2; cases g2
  have hd : ∀ k v, [p0, (S rows).counts, controls, controls + (S rows).refs + (lengthsOf width cs).sum, width, end_][k]? = some v → w.get k = ok v := fun k v hk => by
    have := h.heads.get hk
    rwa [Nat.zero_add] at this
  unfold valueRow
  rw [valuesBefore_is h hb top hi]
  simp only [ok_then, hd 0 _ rfl]
  have hx : b[p0 + i]? = some c := by rw [(stands_iff.mp h.shapes_).2 i (by have := h.count; omega), hc]
  rw [byteAt_is hx]
  simp only [ok_then]
  rw [hr]
  simp only [ok_then, hd 3 _ rfl, hd 5 _ rfl, hd 2 _ rfl, hd 4 _ rfl, hd 1 _ rfl]
  have rf := h.refs
  have cutting : RowsOfAFile.cut b (controls + (S rows).refs + (lengthsOf width cs).sum + (S i).scalars) sc = ok ((b.drop (controls + (S rows).refs + (lengthsOf width cs).sum + (S i).scalars)).take sc) := cut_of (by omega)
  by_cases e : r = 0
  · subst e
    simp only [↓reduceIte, ok_then, cutting]
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right (by omega)]
    obtain ⟨v, l1, l2⟩ := long_between (m := (S i).refs / 16 * 16) (k := (S i).refs) h.stands (by omega) hw.2 (by omega) (by omega) (by omega)
    rw [l1]
    simp only [ok_then]
    have pl := h.places ((S i).refs / 16) (by omega)
    have gt : w.get (end_ + (S i).refs / 16) = ok (controls + (S rows).refs + ((lengthsOf width cs).take (16 * ((S i).refs / 16))).sum) := by
      rw [Words.get, ite_eq_left (by have := h.long; omega), pl]
    rw [gt]
    simp only [ok_then, cutting]
    have e2 : controls + (S rows).refs + ((lengthsOf width cs).take (16 * ((S i).refs / 16))).sum + v = numbersAt controls (S rows).refs width cs (S i).refs := by
      rw [Nat.mul_comm 16, Nat.add_assoc, l2]; rfl
    rw [e2]

/-- **What `References::number_at` says:** where the number of reference `j` begins, one that there is, of a row whose first one is the piece's `first`-th. -/
theorem refNumber_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {f : Found} {j : Nat} (hj : j < f.n) (hf : f.first + f.n ≤ (S rows).refs)
    (hn : f.numbers = numbersAt controls (S rows).refs width cs f.first) :
    refNumber b w f j = ok (numbersAt controls (S rows).refs width cs (f.first + j)) := by
  have hw : 1 ≤ width ∧ width ≤ 3 := by rw [h.width_is]; exact valueWidth_is _
  have ends := h.ends
  have rf := h.refs
  have hd : ∀ k v, [p0, (S rows).counts, controls, controls + (S rows).refs + (lengthsOf width cs).sum, width, end_][k]? = some v → w.get k = ok v := fun k v hk => by
    have := h.heads.get hk
    rwa [Nat.zero_add] at this
  unfold refNumber
  simp only [hd 2 _ rfl, hd 4 _ rfl, hd 5 _ rfl, ok_then]
  by_cases l16 : j < 16
  · rw [ite_eq_left l16, ite_eq_right (by omega)]
    obtain ⟨v, l1, l2⟩ := long_between (m := f.first) (k := f.first + j) h.stands (by omega) hw.2 (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at l1
    rw [l1]
    simp only [ok_then]
    rw [hn, show numbersAt controls (S rows).refs width cs f.first + v = numbersAt controls (S rows).refs width cs (f.first + j) by unfold numbersAt; omega]
  · rw [ite_eq_right l16, ite_eq_right (by omega)]
    obtain ⟨v, l1, l2⟩ := long_between (m := (f.first + j) / 16 * 16) (k := f.first + j) h.stands (by omega) hw.2 (by omega) (by omega) (by omega)
    rw [show f.first + j - (f.first + j) / 16 * 16 = (f.first + j) % 16 by omega] at l1
    have pl := h.places ((f.first + j) / 16) (by omega)
    have gt : w.get (end_ + (f.first + j) / 16) = ok (controls + (S rows).refs + ((lengthsOf width cs).take (16 * ((f.first + j) / 16))).sum) := by
      rw [Words.get, ite_eq_left (by have := h.long; omega), pl]
    rw [l1, gt]
    simp only [ok_then]
    rw [show controls + (S rows).refs + ((lengthsOf width cs).take (16 * ((f.first + j) / 16))).sum + v = numbersAt controls (S rows).refs width cs (f.first + j) by
      unfold numbersAt; rw [Nat.mul_comm 16]; omega]

/-- **What `References::get` reads:** reference `j` of a row whose first one is the piece's `first`-th. -/
theorem refGet_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {f : Found} {id j : Nat} (hj : j < f.n) (hf : f.first + f.n ≤ (S rows).refs)
    (hn : f.numbers = numbersAt controls (S rows).refs width cs f.first) :
    ∃ c, cs[f.first + j]? = some c ∧ refGet b w f id j = (refRead b w f id j c.toNat (numbersAt controls (S rows).refs width cs (f.first + j)) width >>= fun r => ok r.1) := by
  have rf := h.refs
  have hd : ∀ k v, [p0, (S rows).counts, controls, controls + (S rows).refs + (lengthsOf width cs).sum, width, end_][k]? = some v → w.get k = ok v := fun k v hk => by
    have := h.heads.get hk
    rwa [Nat.zero_add] at this
  have hc : cs[f.first + j]? = some cs[f.first + j] := List.getElem?_eq_getElem (by omega)
  refine ⟨_, hc, ?_⟩
  have hx : b[controls + (f.first + j)]? = some cs[f.first + j] := by rw [(stands_iff.mp h.stands).2 _ (by omega), hc]
  unfold refGet
  rw [ite_eq_right (by omega)]
  simp only [hd 2 _ rfl, hd 4 _ rfl, ok_then]
  rw [refNumber_is h hj hf hn, byteAt_is hx]
  simp only [ok_then]

end

end RowsOfAFile

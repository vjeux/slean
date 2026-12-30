import RowsOfAFile.ValuesRow

/-!
# A value's reference
-/

namespace RowsOfAFile

open Out

/-! ## The far numbers of a kind -/

theorem HasFars.nth {w : Words} {kind next k : Nat} {fars : List (List Nat)} (h : HasFars w kind next fars) (hk : k < fars.length) :
    ∃ from_ far, fars[k]? = some far ∧ from_ = next + farWords kind ((fars.map List.length).take k) ∧ w.get (6 + (kind + k)) = ok from_ ∧ w.Has from_ (farAsWords (kind + k) far) ∧ (∀ x ∈ far, x < farLimit (kind + k)) ∧
      from_ + wordsOf (kind + k) * far.length ≤ next + farWords kind (fars.map List.length) ∧ (k + 1 < fars.length → w.get (7 + (kind + k)) = ok (from_ + wordsOf (kind + k) * far.length)) ∧
      (k + 1 = fars.length → from_ + wordsOf (kind + k) * far.length = next + farWords kind (fars.map List.length)) := by
  induction fars generalizing kind next k with
  | nil => simp at hk
  | cons far fars ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have g1 := h1.get (j := 0) rfl
    rw [Nat.add_zero] at g1
    cases k with
    | zero =>
      refine ⟨next, far, rfl, by simp [farWords], by simpa using g1, by simpa using h2, by simpa using h3, by simp only [List.map_cons, farWords, Nat.add_zero]; omega, fun l => ?_, fun l => ?_⟩
      · cases fars with
        | nil => simp at l
        | cons far' fars =>
          have := h4.1.get (j := 0) rfl
          rw [Nat.add_zero, show 6 + (kind + 1) = 7 + kind by omega] at this
          simpa using this
      · have : fars = [] := by simpa using l
        subst this
        simp [farWords]
    | succ k =>
      obtain ⟨from_, far', e1, e2, e3, e4, e5, e6, e7, e8⟩ := ih h4 (k := k) (by simpa using hk)
      rw [show kind + 1 + k = kind + (k + 1) by omega] at e3 e4 e5 e6 e7 e8
      refine ⟨from_, far', by simpa using e1, ?_, e3, e4, e5, ?_, fun l => e7 (by simpa using l), fun l => ?_⟩
      · rw [e2]; simp only [List.map_cons, List.take_succ_cons, farWords]; omega
      · simp only [List.map_cons, farWords]; omega
      · have := e8 (by simpa using l); simp only [List.map_cons, farWords]; omega

section
variable {b : Bytes} {w : Words} {rows : Nat} {shapes : List Shape} {fars : List (List Nat)} {S : Nat → Counted} {says cs : Bytes} {p0 controls end_ width : Nat}

/-- Where the far numbers of the kind `k` are, and where they end. -/
theorem ValueWorked.kind_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {k : Nat} (hk : k < 8) :
    ∃ from_ far, fars[k]? = some far ∧ w.get (6 + k) = ok from_ ∧ w.get (7 + k) = ok (from_ + wordsOf k * far.length) ∧ w.Has from_ (farAsWords k far) ∧ (∀ x ∈ far, x < farLimit k) ∧ from_ + wordsOf k * far.length ≤ w.len := by
  obtain ⟨from_, far, e1, -, e3, e4, e5, e6, e7, e8⟩ := h.far.nth (k := k) (by have := h.eight; omega)
  rw [Nat.zero_add] at e3 e4 e5 e6 e7 e8
  refine ⟨from_, far, e1, e3, ?_, e4, e5, by have := h.long; have := h.end_is; omega⟩
  by_cases c : k + 1 < fars.length
  · exact e7 c
  · have := h.eight
    have k7 : k = 7 := by omega
    subst k7
    have := h.last.get (j := 0) rfl
    rw [e8 (by omega), ← h.end_is]
    exact this

/-- **A far number's place gives the number.** -/
theorem refFar_is (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {k v x : Nat} {far : List Nat} (hk : k < 8) (hf : fars[k]? = some far) (hv : far[v]? = some x) : refFar w k v = ok x := by
  obtain ⟨from_, far', e1, e2, e3, e4, e5, e6⟩ := h.kind_is hk
  rw [hf] at e1; cases e1
  have hv' : v < far.length := (List.getElem?_eq_some_iff.mp hv).1
  have k7 : k &&& 7 = k := by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, and_low]; omega
  have lim := e5 x (List.mem_of_getElem? hv)
  unfold refFar
  rw [k7, e2, e3]
  simp only [ok_then]
  by_cases z : k = 0
  · subst z
    simp only [farAsWords, wordsOf, ↓reduceIte] at e4 ⊢
    rw [ite_eq_right (by omega)]
    obtain ⟨t1, t2⟩ := twos_at hv
    have g1 := e4.get t1
    have g2 := e4.get t2
    rw [← Nat.add_assoc] at g2
    simp only [g1, g2, ok_then]
    congr 1
    rw [or_shift (Nat.mod_lt _ (by decide))]
    omega
  · simp only [farAsWords, wordsOf, z, ↓reduceIte, Nat.one_mul] at e4 ⊢
    rw [ite_eq_right (by omega), e4.get hv]
    simp

/-- And whatever the kind and the place are, it's no panic. -/
theorem refFar_calm (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) (k v : Nat) : Calm (refFar w k v) := by
  have k8 : k &&& 7 < 8 := by have : k &&& 7 ≤ 7 := Nat.and_le_right; omega
  obtain ⟨from_, far, e1, e2, e3, e4, e5, e6⟩ := h.kind_is k8
  unfold refFar
  rw [e2, e3]
  simp only [ok_then]
  have get : ∀ j, j < w.len → w.get j = ok (w.at_ j) := fun j hj => by rw [Words.get, ite_eq_left hj]
  by_cases z : k = 0
  · subst z
    simp only [↓reduceIte, show (0 &&& 7 : Nat) = 0 from rfl, wordsOf] at e6 ⊢
    by_cases lt : from_ + 2 * v ≥ from_ + 2 * far.length
    · rw [ite_eq_left lt]; exact calm_no
    · rw [ite_eq_right lt, get _ (by omega), get _ (by omega)]
      exact calm_ok _
  · simp only [z, ↓reduceIte]
    by_cases lt : from_ + 1 * v ≥ from_ + wordsOf (k &&& 7) * far.length
    · rw [ite_eq_left lt]; exact calm_no
    · rw [ite_eq_right lt, get _ (by omega)]
      exact calm_ok _

/-- The kind of a reference is no panic either, in a piece that's whole and with shapes that have sixteen bytes of kinds each. -/
theorem refKind_calm {f : Found} {i : Nat} (hk : f.shape.kinds.length = 16) (hi : f.kinds + i < b.length) : Calm (refKind b f i) := by
  unfold refKind
  split
  · exact calm_then (calm_of _) fun _ _ => calm_ok _
  · split
    · have : f.shape.kinds[0]? = some f.shape.kinds[0] := List.getElem?_eq_getElem (by omega)
      rw [this]; exact calm_ok _
    · obtain ⟨c, -, hc⟩ := byteAt_calm hi
      rw [hc]; exact calm_ok _

/-- **A reference of a piece that's whole** is one, or none; and never a panic. Where the next one's number begins is known by the control byte alone. -/
theorem refRead_ok (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width) {f : Found} {i k id : Nat} {c : UInt8} (hk : f.shape.kinds.length = 16) (hi : f.kinds + i < b.length) (hc : cs[k]? = some c) :
    Calm (refRead b w f id i c.toNat (numbersAt controls (S rows).refs width cs k) width) ∧
      ∀ r p, refRead b w f id i c.toNat (numbersAt controls (S rows).refs width cs k) width = ok (r, p) → p = numbersAt controls (S rows).refs width cs (k + 1) := by
  have ends := h.ends
  have le := lengthsOf_take_le width cs k
  have next : numbersAt controls (S rows).refs width cs k + long4 width (howOf c.toNat) = numbersAt controls (S rows).refs width cs (k + 1) := by
    unfold numbersAt
    rw [List.take_add_one]
    simp [lengthsOf, hc, Nat.add_assoc]
  unfold refRead
  refine ⟨calm_then (refKind_calm hk hi) fun kind _ => calm_then (calm_word (by unfold numbersAt; omega)) fun _ _ => calm_then ?_ fun _ _ => calm_then (calm_of _) fun _ _ => calm_ok _, fun r p e => ?_⟩
  · split
    · exact refFar_calm h _ _
    · split
      · split <;> nofun
      · exact calm_ok _
  · obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    cases e
    exact next

end

end RowsOfAFile

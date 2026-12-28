import BigNumbers.Karatsuba

/-!
# Products of two numbers of one length that the compiler knows

`of_one_length` is what `Nat.powMod` multiplies and squares by for a modulus of up to twelve limbs. It takes the ways that every product has, proved in
`Products.lean` and `Karatsuba.lean`, and whichever it takes, it gives the product (`ofOneLength_right`).

| here | in the code | as read |
|---|---|---|
| `ofOneLength` | `engines/slean-base/src/mag/mul.rs` `of_one_length` | `913bd1b9` |
-/

namespace BigNumbers

/-- `of_one_length`, of two numbers that are one slice or not. -/
def ofOneLength (w : Nat) (θ : Limits) (same : Bool) (a b : List Nat) : List Nat :=
  if a.length = 2 ∨ same = false ∧ a.length < 6 then byHand (2 ^ w) b (List.replicate b.length 0) a (List.replicate a.length 0)
  else if same = true ∧ a.length = 6 then squarePieces w θ.rows 3 a
  else if same = true ∧ a.length ≤ 8 then squareFew w a
  else if same = true ∧ oneKnownLength θ true a b = true then ofLength w θ a.length true a b
  else if same = false ∧ oneKnownLength θ false a b = true then ofLength w θ a.length false a b
  else school (2 ^ w) θ.rows a b

/-- **`of_one_length` is the product,** of two numbers of one length. -/
theorem ofOneLength_right {w : Nat} (hw : 2 ≤ w) {θ : Limits} (hr : 0 < θ.rows) (hh : 2 ≤ θ.halves) (hq : 2 ≤ θ.squareHalves) {same : Bool} {a b : List Nat}
    (hs : same = true → a = b) (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (e : b.length = a.length) (some : 0 < a.length) :
    value (2 ^ w) (ofOneLength w θ same a b) = value (2 ^ w) a * value (2 ^ w) b ∧ (ofOneLength w θ same a b).length = 2 * a.length
      ∧ Limbs (2 ^ w) (ofOneLength w θ same a b) := by
  have h0 : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [ofOneLength]
  split
  · obtain ⟨v, l, L⟩ := byHand_right (sum := List.replicate b.length 0) (rs := List.replicate a.length 0) hb (by omega) (Limbs.zeros h0 _) (by simp) ha
      (Limbs.zeros h0 _) (by simp)
    rw [value_zeros, value_zeros, Nat.add_zero, Nat.mul_comm] at v
    exact ⟨v, by omega, L⟩
  split
  · next c => rw [← hs c.1]; exact squarePieces_right (k := 3) (by omega) hr (by omega) ha
  split
  · next c => rw [← hs c.1]; exact squareFew_right (by omega) ha some
  split
  · next c =>
    obtain ⟨v, l, L⟩ := ofLength_right hw hr hh hq a.length (same := true) (fun _ => hs c.1) ha hb e.symm
    exact ⟨v, by omega, L⟩
  split
  · obtain ⟨v, l, L⟩ := ofLength_right hw hr hh hq a.length (same := false) (by simp) ha hb e.symm
    exact ⟨v, by omega, L⟩
  · obtain ⟨v, l, L⟩ := school_right hr h0 ha hb
    exact ⟨v, by omega, L⟩

end BigNumbers

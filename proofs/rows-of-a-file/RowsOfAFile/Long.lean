import RowsOfAFile.Said

/-!
# How many bytes the numbers of several references have

`how` and `long` of `rows.rs`: eight control bytes at once.
-/

namespace RowsOfAFile

open Out

/-- `how`: how the number is said whose control byte is `c`. -/
def howOf (c : Nat) : Nat := c >>> 4 &&& 3

/-- `u64::MAX / 0xFF`: each byte is 1. -/
def ONES : Nat := 0x0101010101010101

/-- `count_ones` of 64 bits. -/
def countOnes (v : Nat) : Nat := go 64 v
where go : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => v % 2 + go n (v / 2)

/-- `half` in `long`: of the `n` control bytes those from the `8 * k`-th on, eight at most. (`u64::MAX.checked_shr(64 - 8 * n)`, which is none for 64: 0.) -/
def half (b : Bytes) (n width k : Nat) : Out Nat := do
  let n := min (n - 8 * k) 8
  let its := if n = 0 then 0 else (2 ^ 64 - 1) >>> (64 - 8 * n)
  let word ← wordAt b (8 * k)
  let how := word >>> 4 &&& 3 * ONES &&& its
  let far := countOnes (how &&& how >>> 1 &&& ONES)
  ok ((how * ONES % 2 ^ 64) >>> 56 - (3 - width) * far)

/-- `long`: how many bytes the numbers have whose control bytes are the first `n` of `b`, up to 16. -/
def long (b : Bytes) (n width : Nat) : Out Nat := do
  let x ← half b n width 0
  let y ← half b n width 1
  ok (x + y)

/-- What that is: each has as many as its control byte says. -/
def lengthsOf (width : Nat) (cs : Bytes) : List Nat := cs.map fun c => long4 width (howOf c.toNat)

theorem howOf_lt (c : Nat) : howOf c < 4 := by have : c >>> 4 &&& 3 ≤ 3 := Nat.and_le_right; unfold howOf; omega

/-- Bytes with a mark in each: `le` of eight of them, as sums. -/
theorem le8 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) : le [a0, a1, a2, a3, a4, a5, a6, a7] =
    a0.toNat + 2 ^ 8 * (a1.toNat + 2 ^ 8 * (a2.toNat + 2 ^ 8 * (a3.toNat + 2 ^ 8 * (a4.toNat + 2 ^ 8 * (a5.toNat + 2 ^ 8 * (a6.toNat + 2 ^ 8 * a7.toNat)))))) := by
  simp only [le, Nat.mul_zero, Nat.add_zero, Nat.reducePow]

theorem how_byte (c : UInt8) : (c.toNat &&& 0x30) = 16 * howOf c.toNat := by
  have h := c.toNat_lt
  have e1 : c.toNat = c.toNat % 16 + 2 ^ 4 * (c.toNat / 16) := by omega
  have e2 : howOf c.toNat = c.toNat / 16 % 4 := by
    rw [howOf, Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 from rfl, and_low]
  have e3 := and_split (k := 4) (a := c.toNat % 16) (x := c.toNat / 16) (m := 0) (y := 2 ^ 2 - 1) (by omega) (by decide)
  rw [← e1, and_low, Nat.and_zero, Nat.zero_add] at e3
  rw [e2]
  simpa using e3

/-- `v >> 4 & 3 * ONES`: how each of the eight says its number. -/
theorem hows_is (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) : le [a0, a1, a2, a3, a4, a5, a6, a7] >>> 4 &&& 3 * ONES =
    howOf a0.toNat + 2 ^ 8 * (howOf a1.toNat + 2 ^ 8 * (howOf a2.toNat + 2 ^ 8 * (howOf a3.toNat + 2 ^ 8 * (howOf a4.toNat + 2 ^ 8 * (howOf a5.toNat + 2 ^ 8 * (howOf a6.toNat + 2 ^ 8 * howOf a7.toNat)))))) := by
  rw [shift_and _ _ 4 (by decide), show (3 * ONES) <<< 4 = 0x30 + 2 ^ 8 * (0x30 + 2 ^ 8 * (0x30 + 2 ^ 8 * (0x30 + 2 ^ 8 * (0x30 + 2 ^ 8 * (0x30 + 2 ^ 8 * (0x30 + 2 ^ 8 * 0x30)))))) by decide, le8]
  rw [and_split a0.toNat_lt (by decide), and_split a1.toNat_lt (by decide), and_split a2.toNat_lt (by decide), and_split a3.toNat_lt (by decide), and_split a4.toNat_lt (by decide), and_split a5.toNat_lt (by decide), and_split a6.toNat_lt (by decide)]
  simp only [how_byte]
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The marks at the lowest bit of each byte. -/
theorem countOnes_marks (e : Nat → Bool) : countOnes ((e 0).toNat + 2 ^ 8 * ((e 1).toNat + 2 ^ 8 * ((e 2).toNat + 2 ^ 8 * ((e 3).toNat + 2 ^ 8 * ((e 4).toNat + 2 ^ 8 * ((e 5).toNat + 2 ^ 8 * ((e 6).toNat + 2 ^ 8 * (e 7).toNat))))))) =
    (e 0).toNat + (e 1).toNat + (e 2).toNat + (e 3).toNat + (e 4).toNat + (e 5).toNat + (e 6).toNat + (e 7).toNat := by
  have key : ∀ a b c d f g h i : Bool, countOnes (a.toNat + 2 ^ 8 * (b.toNat + 2 ^ 8 * (c.toNat + 2 ^ 8 * (d.toNat + 2 ^ 8 * (f.toNat + 2 ^ 8 * (g.toNat + 2 ^ 8 * (h.toNat + 2 ^ 8 * i.toNat))))))) =
    a.toNat + b.toNat + c.toNat + d.toNat + f.toNat + g.toNat + h.toNat + i.toNat := by decide
  exact key _ _ _ _ _ _ _ _

/-- Eight numbers of two bits, a byte each. -/
def spread (g : Nat → Nat) : Nat := g 0 + 2 ^ 8 * (g 1 + 2 ^ 8 * (g 2 + 2 ^ 8 * (g 3 + 2 ^ 8 * (g 4 + 2 ^ 8 * (g 5 + 2 ^ 8 * (g 6 + 2 ^ 8 * g 7))))))

/-- `how & how >> 1 & ONES`: where it's a far one. -/
theorem fars_is (g : Nat → Nat) (h : ∀ i, g i < 4) : spread g &&& spread g >>> 1 &&& ONES = spread fun i => (decide (g i = 3)).toNat := by
  have b : ∀ a : Nat, a < 4 → (a &&& 2) = 2 * (a / 2) ∧ (a &&& a / 2) = (decide (a = 3)).toNat := by decide
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  rw [Nat.and_assoc, shift_and _ ONES 1 (by decide)]
  have e : spread g &&& ONES <<< 1 = 2 * (g 0 / 2) + 2 ^ 8 * (2 * (g 1 / 2) + 2 ^ 8 * (2 * (g 2 / 2) + 2 ^ 8 * (2 * (g 3 / 2) + 2 ^ 8 * (2 * (g 4 / 2) + 2 ^ 8 * (2 * (g 5 / 2) + 2 ^ 8 * (2 * (g 6 / 2) + 2 ^ 8 * (2 * (g 7 / 2)))))))) := by
    rw [show ONES <<< 1 = 2 + 2 ^ 8 * (2 + 2 ^ 8 * (2 + 2 ^ 8 * (2 + 2 ^ 8 * (2 + 2 ^ 8 * (2 + 2 ^ 8 * (2 + 2 ^ 8 * 2)))))) by decide, spread]
    rw [and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide)]
    rw [(b _ h0).1, (b _ h1).1, (b _ h2).1, (b _ h3).1, (b _ h4).1, (b _ h5).1, (b _ h6).1, (b _ h7).1]
  rw [e, Nat.shiftRight_eq_div_pow]
  rw [show (2 * (g 0 / 2) + 2 ^ 8 * (2 * (g 1 / 2) + 2 ^ 8 * (2 * (g 2 / 2) + 2 ^ 8 * (2 * (g 3 / 2) + 2 ^ 8 * (2 * (g 4 / 2) + 2 ^ 8 * (2 * (g 5 / 2) + 2 ^ 8 * (2 * (g 6 / 2) + 2 ^ 8 * (2 * (g 7 / 2)))))))) ) / 2 ^ 1 =
    g 0 / 2 + 2 ^ 8 * (g 1 / 2 + 2 ^ 8 * (g 2 / 2 + 2 ^ 8 * (g 3 / 2 + 2 ^ 8 * (g 4 / 2 + 2 ^ 8 * (g 5 / 2 + 2 ^ 8 * (g 6 / 2 + 2 ^ 8 * (g 7 / 2))))))) by omega]
  unfold spread
  rw [and_split (by omega) (by omega), and_split (by omega) (by omega), and_split (by omega) (by omega), and_split (by omega) (by omega), and_split (by omega) (by omega), and_split (by omega) (by omega), and_split (by omega) (by omega)]
  rw [(b _ h0).2, (b _ h1).2, (b _ h2).2, (b _ h3).2, (b _ h4).2, (b _ h5).2, (b _ h6).2, (b _ h7).2]

/-- **The sum that `half` works out** of eight of them at once. -/
theorem half_sum (g : Nat → Nat) (h : ∀ i, g i < 4) {w : Nat} (hw : w ≤ 3) :
    (spread g * ONES % 2 ^ 64) >>> 56 - (3 - w) * countOnes (spread g &&& spread g >>> 1 &&& ONES) =
      long4 w (g 0) + long4 w (g 1) + long4 w (g 2) + long4 w (g 3) + long4 w (g 4) + long4 w (g 5) + long4 w (g 6) + long4 w (g 7) := by
  have marks : countOnes (spread fun i => (decide (g i = 3)).toNat) = _ := countOnes_marks fun i => decide (g i = 3)
  rw [fars_is g h, marks, Nat.shiftRight_eq_div_pow]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  -- (the eighth byte of the product is the sum of all; those below it are sums, too, and none has more than eight bits)
  have top : spread g * ONES % 2 ^ 64 / 2 ^ 56 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
    unfold spread ONES
    generalize g 0 = g0 at *; generalize g 1 = g1 at *; generalize g 2 = g2 at *; generalize g 3 = g3 at *
    generalize g 4 = g4 at *; generalize g 5 = g5 at *; generalize g 6 = g6 at *; generalize g 7 = g7 at *
    let low := g0 + 2 ^ 8 * ((g0 + g1) + 2 ^ 8 * ((g0 + g1 + g2) + 2 ^ 8 * ((g0 + g1 + g2 + g3) + 2 ^ 8 * ((g0 + g1 + g2 + g3 + g4) + 2 ^ 8 * ((g0 + g1 + g2 + g3 + g4 + g5) + 2 ^ 8 * (g0 + g1 + g2 + g3 + g4 + g5 + g6))))))
    have small : low < 2 ^ 56 := by simp only [low]; omega
    have all : (g0 + 2 ^ 8 * (g1 + 2 ^ 8 * (g2 + 2 ^ 8 * (g3 + 2 ^ 8 * (g4 + 2 ^ 8 * (g5 + 2 ^ 8 * (g6 + 2 ^ 8 * g7))))))) * 0x0101010101010101 =
        (low + 2 ^ 56 * (g0 + g1 + g2 + g3 + g4 + g5 + g6 + g7)) + 2 ^ 64 * ((g1 + g2 + g3 + g4 + g5 + g6 + g7) + 2 ^ 8 * ((g2 + g3 + g4 + g5 + g6 + g7) + 2 ^ 8 * ((g3 + g4 + g5 + g6 + g7) + 2 ^ 8 * ((g4 + g5 + g6 + g7) +
          2 ^ 8 * ((g5 + g6 + g7) + 2 ^ 8 * ((g6 + g7) + 2 ^ 8 * g7)))))) := by simp only [low]; omega
    rw [all, Nat.add_mul_mod_self_left]
    generalize low = low at small ⊢
    omega
  rw [top]
  have one : ∀ a : Nat, a < 4 → long4 w a + (3 - w) * (decide (a = 3)).toNat = a := by
    intro a ha
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [long4]
    omega
  have o0 := one _ h0; have o1 := one _ h1; have o2 := one _ h2; have o3 := one _ h3; have o4 := one _ h4; have o5 := one _ h5; have o6 := one _ h6; have o7 := one _ h7
  simp only [Nat.mul_add]
  omega

theorem half_is {b : Bytes} {n w k : Nat} (hw : w ≤ 3) (hb : 8 * k + 8 ≤ b.length) : half b n w k = ok (lengthsOf w (((b.drop (8 * k)).take 8).take (n - 8 * k))).sum := by
  have len : ((b.drop (8 * k)).take 8).length = 8 := by simp; omega
  unfold half wordAt
  rw [cut_of hb]
  simp only [map_ok, ok_then]
  generalize (b.drop (8 * k)).take 8 = xs at *
  match xs, len with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    rw [hows_is]
    have l0 := howOf_lt a0.toNat; have l1 := howOf_lt a1.toNat; have l2 := howOf_lt a2.toNat; have l3 := howOf_lt a3.toNat
    have l4 := howOf_lt a4.toNat; have l5 := howOf_lt a5.toNat; have l6 := howOf_lt a6.toNat; have l7 := howOf_lt a7.toNat
    have z : long4 w 0 = 0 := rfl
    have sums : lengthsOf w ([a0, a1, a2, a3, a4, a5, a6, a7].take (n - 8 * k)) = lengthsOf w ([a0, a1, a2, a3, a4, a5, a6, a7].take (min (n - 8 * k) 8)) := by
      congr 1
      rw [← List.take_take]; rfl
    rw [sums]
    have hm : min (n - 8 * k) 8 = 0 ∨ min (n - 8 * k) 8 = 1 ∨ min (n - 8 * k) 8 = 2 ∨ min (n - 8 * k) 8 = 3 ∨ min (n - 8 * k) 8 = 4 ∨ min (n - 8 * k) 8 = 5 ∨ min (n - 8 * k) 8 = 6 ∨ min (n - 8 * k) 8 = 7 ∨ min (n - 8 * k) 8 = 8 := by omega
    generalize min (n - 8 * k) 8 = m at *
    simp only [lengthsOf, List.map_take, List.map_cons, List.map_nil]
    generalize howOf a0.toNat = h0 at *; generalize howOf a1.toNat = h1 at *; generalize howOf a2.toNat = h2 at *; generalize howOf a3.toNat = h3 at *
    generalize howOf a4.toNat = h4 at *; generalize howOf a5.toNat = h5 at *; generalize howOf a6.toNat = h6 at *; generalize howOf a7.toNat = h7 at *
    have its : (if m = 0 then 0 else (2 ^ 64 - 1) >>> (64 - 8 * m)) = 2 ^ (8 * m) - 1 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [its, and_low]
    let g : Nat → Nat := fun i => if i < m then (match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6 | _ => h7) else 0
    have g4 : ∀ i, g i < 4 := by
      intro i
      simp only [g]
      split
      · split <;> assumption
      · decide
    have e : (h0 + 2 ^ 8 * (h1 + 2 ^ 8 * (h2 + 2 ^ 8 * (h3 + 2 ^ 8 * (h4 + 2 ^ 8 * (h5 + 2 ^ 8 * (h6 + 2 ^ 8 * h7))))))) % 2 ^ (8 * m) = spread g := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [spread, g] <;> omega
    rw [e, half_sum g g4 hw]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [g, z] <;> omega

theorem half_calm {b : Bytes} {n w k : Nat} (hb : 8 * k + 8 ≤ b.length) : Calm (half b n w k) := by
  unfold half
  exact calm_then (calm_word hb) fun _ _ => calm_ok _

/-- **All at once is as one by one:** `long` gives the sum of what each of the first `n` control bytes says, for `n` up to 16. -/
theorem long_is {b : Bytes} {n w : Nat} (hw : w ≤ 3) (hn : n ≤ 16) (hb : 16 ≤ b.length) : long b n w = ok (lengthsOf w (b.take n)).sum := by
  unfold long
  rw [half_is hw (by omega), half_is hw (by omega)]
  simp only [ok_then, Nat.mul_zero, List.drop_zero, Nat.sub_zero, Nat.mul_one]
  have e : b.take n = ((b.take 8).take n) ++ (((b.drop 8).take 8).take (n - 8)) := by
    rw [List.take_take, List.take_take]
    by_cases h : n ≤ 8
    · rw [Nat.min_eq_left h, show n - 8 = 0 by omega]; simp
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_left (by omega), show n = 8 + (n - 8) by omega, List.take_add, Nat.add_sub_cancel_left]
  rw [e]
  simp only [lengthsOf, List.map_append, List.sum_append]

theorem long_calm {b : Bytes} {n w : Nat} (hb : 16 ≤ b.length) : Calm (long b n w) := by
  unfold long
  exact calm_then (half_calm (by omega)) fun _ _ => calm_then (half_calm (by omega)) fun _ _ => calm_ok _

end RowsOfAFile

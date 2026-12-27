import BigNumbers.Shifts

/-!
# Division by one limb

N. Möller and T. Granlund's division of two limbs by one with the divisor's inverse ("Improved division by invariant integers", IEEE Transactions on
Computers 60, 2011, Algorithm 4): two products in the place of a division. Here it's proved for any base, so that it holds for `β²` too: that's how the
code divides two limbs of a number at a time.

| here | in the code | as read |
|---|---|---|
| `reciprocal` | `engines/slean-base/src/mag/div.rs` `reciprocal` | `1ee41ebc` |
| `rest` | `engines/slean-base/src/mag/div.rs` `rest` | `c15bf91e` |
| `div2by1` | `engines/slean-base/src/mag/div.rs` `div_2by1` | `0b7e1a59` |
| `reciprocalOfPairs` | `engines/slean-base/src/mag/div.rs` `reciprocal_of_pairs` | `5a705c89` |
| `div3by1` | `engines/slean-base/src/mag/div.rs` `div_3by1` | `5adac17f` |
| `shiftedLimbs`; `from_below` | `engines/slean-base/src/mag/div.rs` `shifted_limb` | `bcee1953` |
| `digits` | `engines/slean-base/src/mag/div.rs` `digits` | `a6363bc6` |
| `limbLoop`, `byLimb` | `engines/slean-base/src/mag/div.rs` `by_limb` | `dfe03b1f` |
| `byLimb`, and zeros above | `engines/slean-base/src/mag/div.rs` `div_limb` | `ae2b6577` |
| `byLimb`, without the quotient | `engines/slean-base/src/mag/div.rs` `rem_limb` | `3c814330` |
-/

namespace BigNumbers

/-- `reciprocal`: `⌊(β² - 1) / d⌋ - β`, as the code computes it. -/
def reciprocal (β d : Nat) : Nat := ((β - 1 - d) * β + (β - 1)) / d

theorem reciprocal_right {β d : Nat} (hd : 0 < d) (lt : d < β) (norm : β ≤ 2 * d) :
    ∃ k, (β + reciprocal β d) * d + k = β * β ∧ 0 < k ∧ k ≤ d ∧ reciprocal β d < β := by
  have e : (β - 1 - d) * β + (β - 1) + β * d + 1 = β * β := by
    obtain ⟨c, rfl⟩ : ∃ c, β = d + 1 + c := ⟨β - 1 - d, by omega⟩
    have h1 : d + 1 + c - 1 - d = c := by omega
    have h2 : d + 1 + c - 1 = d + c := by omega
    rw [h1, h2]; grind
  have m := Nat.div_add_mod ((β - 1 - d) * β + (β - 1)) d
  have l := Nat.mod_lt ((β - 1 - d) * β + (β - 1)) hd
  refine ⟨((β - 1 - d) * β + (β - 1)) % d + 1, ?_, by omega, by omega, ?_⟩
  · simp only [reciprocal]
    generalize ((β - 1 - d) * β + (β - 1)) = N at *
    generalize N / d = q at *
    generalize N % d = r at *
    have : (β + q) * d = β * d + d * q := by grind
    rw [this]
    omega
  · rw [reciprocal, Nat.div_lt_iff_lt_mul hd]
    have : β * β ≤ β * (2 * d) := Nat.mul_le_mul_left _ norm
    have : β * (2 * d) = β * d + β * d := by grind
    omega

/-- `rest`, on words: every sum and product that wraps around does so here. -/
def rest (β u0 q below d : Nat) : Nat × Nat :=
  let r := (u0 + β - (q + 1) % β * d % β) % β
  let same := decide (r > below)
  let r := if same then (r + d) % β else r
  if r ≥ d then ((!same).toNat + 1, r - d) else ((!same).toNat, r)

/-- `div_2by1`. -/
def div2by1 (β u1 u0 d v : Nat) : Nat × Nat :=
  let p := v * u1 + u0
  let q := (p / β + u1) % β
  let s := rest β u0 q (p % β) d
  ((q + s.1) % β, s.2)

/-- A quotient and a remainder are the only ones. -/
theorem only {n d a b : Nat} (e : n = a * d + b) (l : b < d) : n / d = a ∧ n % d = b := by
  rw [e, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]
  exact ⟨rfl, rfl⟩

/-- **`div_2by1` divides:** two limbs by one whose top bit is set, where the high limb is below it. -/
theorem div2by1_right {β u1 u0 d : Nat} (lt : d < β) (norm : β ≤ 2 * d) (h1 : u1 < d) (h0 : u0 < β) :
    div2by1 β u1 u0 d (reciprocal β d) = ((u1 * β + u0) / d, (u1 * β + u0) % d) := by
  have hd : 0 < d := by omega
  have hβ : 0 < β := by omega
  obtain ⟨k, hk, k0, k1, hv⟩ := reciprocal_right hd lt norm
  generalize reciprocal β d = v at *
  -- the quotient's first guess, and what's below it
  have hq := Nat.div_add_mod (v * u1 + u0) β
  have hq0 := Nat.mod_lt (v * u1 + u0) hβ
  generalize hp1 : (v * u1 + u0) / β = p1 at *
  generalize hq2 : (v * u1 + u0) % β = q0 at *
  generalize hq1 : p1 + u1 = q1 at *
  -- in integers: what the guess and one more leave, times `β`
  have key : (β : Int) * ((u1 * β + u0 : Int) - (q1 + 1) * d) = u1 * k + u0 * (β - d) + q0 * d - β * d := by
    have a : (β * p1 + q0 : Int) = v * u1 + u0 := by exact_mod_cast hq
    have b : ((β + v) * d + k : Int) = β * β := by exact_mod_cast hk
    have c : (β * q1 : Int) = v * u1 + u0 - q0 + β * u1 := by
      have : (q1 : Int) = p1 + u1 := by exact_mod_cast hq1.symm
      rw [this, Int.mul_add]; omega
    have e : (β : Int) * ((u1 * β + u0 : Int) - (q1 + 1) * d) = β * (u1 * β + u0) - (β * q1) * d - β * d := by grind
    rw [e, c]
    have : (u1 * k : Int) = u1 * (β * β - (β + v) * d) := by rw [← b]; grind
    rw [this]; grind
  have low : -(d : Int) ≤ (u1 * β + u0 : Int) - (q1 + 1) * d := by
    apply Int.le_of_mul_le_mul_left (a := β) _ (by omega)
    rw [key]
    have : (0 : Int) ≤ u1 * k := by exact_mod_cast Nat.zero_le _
    have : (0 : Int) ≤ u0 * (β - d) := Int.mul_nonneg (by omega) (by omega)
    have : (0 : Int) ≤ q0 * d := by exact_mod_cast Nat.zero_le _
    have : (β : Int) * -d = -(β * d) := by grind
    omega
  have low' : (q0 : Int) - β < (u1 * β + u0 : Int) - (q1 + 1) * d := by
    apply Int.lt_of_mul_lt_mul_left (a := β) _ (by omega)
    rw [key]
    have : (0 : Int) ≤ u1 * k := by exact_mod_cast Nat.zero_le _
    have : (0 : Int) ≤ u0 * (β - d) := Int.mul_nonneg (by omega) (by omega)
    have : (0 : Int) < (β - q0) * (β - d) := Int.mul_pos (by omega) (by omega)
    grind
  have high {m : Int} (m1 : (β : Int) - d ≤ m) (m2 : (q0 : Int) ≤ m) : (u1 * β + u0 : Int) - (q1 + 1) * d < m := by
    apply Int.lt_of_mul_lt_mul_left (a := β) _ (by omega)
    rw [key]
    have a : (u1 * k : Int) ≤ (d - 1) * d := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have b : (u0 * (β - d) : Int) ≤ (β - 1) * (β - d) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have c : ((β - d) * (β - d) : Int) ≤ m * (β - d) := Int.mul_le_mul_of_nonneg_right m1 (by omega)
    have e : (q0 * d : Int) ≤ m * d := Int.mul_le_mul_of_nonneg_right m2 (by omega)
    grind
  -- which word `r` is
  have q1lt : q1 < β := by
    have a : β * q1 + q0 = v * u1 + u0 + β * u1 := by rw [← hq1, Nat.mul_add]; omega
    have b : (β + v) * (u1 + 1) ≤ (β + v) * d := Nat.mul_le_mul_left _ h1
    have c : (β + v) * (u1 + 1) = v * u1 + β * u1 + β + v := by grind
    apply Nat.lt_of_mul_lt_mul_left (a := β)
    omega
  have hr : (((u0 + β - (q1 + 1) % β * d % β) % β : Nat) : Int) = ((u1 * β + u0 : Int) - (q1 + 1) * d) % β := by
    have e : (q1 + 1) % β * d % β = (q1 + 1) * d % β := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have l := Nat.mod_lt ((q1 + 1) * d) hβ
    rw [e, Int.natCast_emod, Int.natCast_sub (by omega)]
    push_cast
    rw [show (u1 * β + u0 : Int) - (q1 + 1) * d = (u0 - (q1 + 1) * d) + β * u1 by grind, Int.add_mul_emod_self_left,
      show (u0 + β - (q1 + 1) * d % β : Int) = (u0 - (q1 + 1) * d % β) + β * 1 by grind, Int.add_mul_emod_self_left, Int.sub_emod, Int.emod_emod,
      ← Int.sub_emod]
  have q_lt : (u1 * β + u0) / d < β := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have := Nat.mul_le_mul_left β h1
    rw [Nat.mul_succ] at this
    have : β * u1 = u1 * β := Nat.mul_comm _ _
    omega
  simp only [div2by1, rest, hp1, hq2, hq1, Nat.mod_eq_of_lt q1lt]
  generalize hw : (u0 + β - (q1 + 1) % β * d % β) % β = r at *
  have hP : ((q1 + 1) * d : Int) = ((q1 + 1) * d : Nat) := by push_cast; rfl
  have hU : (u1 * β + u0 : Int) = (u1 * β + u0 : Nat) := by push_cast; rfl
  rw [hP, hU] at low low' hr
  simp only [hP, hU] at high
  clear key hP hU
  have p0 : q1 * d + d = (q1 + 1) * d := (Nat.succ_mul q1 d).symm
  have p2 : (q1 + 1) * d + d = (q1 + 2) * d := (Nat.succ_mul (q1 + 1) d).symm
  generalize hU' : u1 * β + u0 = U at *
  generalize hP' : (q1 + 1) * d = P at *
  by_cases neg : (U : Int) - P < 0
  · -- one too many: `r` passed 0
    have e : (r : Int) = U - P + β := by
      rw [hr, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have big : r > q0 := by omega
    have s3 : (r + d) % β = r + d - β := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have s4 : ¬ (r + d - β ≥ d) := by omega
    obtain ⟨o, o'⟩ := only (n := U) (d := d) (a := q1) (b := r + d - β) (by omega) (by omega)
    simp [big, s3, s4, o, o', Nat.mod_eq_of_lt q1lt]
  · have e : (r : Int) = U - P := by
      have := high (m := β) (by omega) (by omega)
      rw [hr, Int.emod_eq_of_lt (by omega) (by omega)]
    by_cases big : r > q0
    · -- the guess was right, and the second step takes the first one back
      have small : (U : Int) - P < β - d := by
        apply Decidable.byContradiction
        intro h
        have := high (m := U - P) (by omega) (by omega)
        omega
      obtain ⟨o, o'⟩ := only (n := U) (d := d) (a := q1 + 1) (b := r) (by omega) (by omega)
      have s3 : (r + d) % β = r + d := Nat.mod_eq_of_lt (by omega)
      simp [big, s3, o, o', Nat.mod_eq_of_lt (show q1 + 1 < β by omega)]
    · by_cases more : r ≥ d
      · -- one too few
        obtain ⟨o, o'⟩ := only (n := U) (d := d) (a := q1 + 2) (b := r - d) (by omega) (by omega)
        simp [big, more, o, o', Nat.mod_eq_of_lt (show q1 + 2 < β by omega)]
      · obtain ⟨o, o'⟩ := only (n := U) (d := d) (a := q1 + 1) (b := r) (by omega) (by omega)
        simp [big, more, o, o', Nat.mod_eq_of_lt (show q1 + 1 < β by omega)]

/-! ## Two limbs at a time -/

/-- `reciprocal_of_pairs`: the high limb is `reciprocal`'s, and the low one what's left of `β² - 1` divided. (`!x` is `β - 1 - x`.) -/
def reciprocalOfPairs (β d v : Nat) : Nat × Nat := ((div2by1 β (β - 1 - v * d % β) (β - 1) d v).1, v)

/-- **`reciprocal_of_pairs` is the inverse of the divisor with a limb 0 below it, in the base `β²`.** -/
theorem reciprocalOfPairs_right {β d : Nat} (lt : d < β) (norm : β ≤ 2 * d) :
    let p := reciprocalOfPairs β d (reciprocal β d)
    p.2 * β + p.1 = reciprocal (β * β) (d * β) ∧ p.1 < β ∧ p.2 < β := by
  have hd : 0 < d := by omega
  obtain ⟨k, hk, k0, k1, hv⟩ := reciprocal_right hd lt norm
  have hr : β - 1 - reciprocal β d * d % β = k - 1 := by
    have e : reciprocal β d * d + β * d + k = β * β := by rw [← hk]; grind
    have m := Nat.div_add_mod (reciprocal β d * d) β
    have l := Nat.mod_lt (reciprocal β d * d) (show 0 < β by omega)
    generalize reciprocal β d * d % β = x at *
    generalize reciprocal β d * d / β = y at *
    -- `x + k` is a multiple of `β`, above 0 and below twice that
    have e : x + k = β * (β - d - y) := by
      have : β * (β - d - y) = β * β - β * d - β * y := by rw [Nat.mul_sub, Nat.mul_sub]
      omega
    have : β - d - y = 1 := by
      have h1 : 0 < β - d - y := by
        apply Nat.pos_of_ne_zero; intro h; rw [h] at e; omega
      have h2 : ¬ 2 ≤ β - d - y := by
        intro h
        have := Nat.mul_le_mul_left β h
        omega
      omega
    rw [this] at e
    omega
  simp only [reciprocalOfPairs, hr, div2by1_right lt norm (show k - 1 < d by omega) (show β - 1 < β by omega)]
  have hB : 0 < d * β := Nat.mul_pos hd (by omega)
  have low : ((k - 1) * β + (β - 1)) / d < β := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have : (k - 1) * β ≤ (d - 1) * β := Nat.mul_le_mul_right _ (by omega)
    have : (d - 1) * β + β = β * d := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, Nat.mul_comm]
    omega
  refine ⟨?_, low, hv⟩
  -- the only number that leaves so little
  obtain ⟨K, hK, K0, K1, _⟩ := reciprocal_right (β := β * β) hB (Nat.mul_lt_mul_of_pos_right lt (by omega))
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ norm)
  have m := Nat.div_add_mod ((k - 1) * β + (β - 1)) d
  have l := Nat.mod_lt ((k - 1) * β + (β - 1)) hd
  generalize ((k - 1) * β + (β - 1)) / d = y at *
  generalize ((k - 1) * β + (β - 1)) % d = x at *
  generalize reciprocal (β * β) (d * β) = V at *
  generalize reciprocal β d = v at *
  have e : (β * β + (v * β + y)) * (d * β) + β * (x + 1) = β * β * (β * β) := by
    have : (k - 1) * β + (β - 1) + 1 = k * β := by
      have : (k - 1) * β + β = k * β := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel k0]
      omega
    have : d * y + (x + 1) = k * β := by omega
    have h : (β * β + (v * β + y)) * d + (x + 1) = β * (β * β) := by
      have : (β * β + (v * β + y)) * d + (x + 1) = β * ((β + v) * d) + (d * y + (x + 1)) := by grind
      rw [this, ‹d * y + (x + 1) = k * β›, Nat.mul_comm k, ← Nat.mul_add, hk]
    have : (β * β + (v * β + y)) * (d * β) + β * (x + 1) = ((β * β + (v * β + y)) * d + (x + 1)) * β := by grind
    rw [this, h]; grind
  have K1' : β * (x + 1) ≤ d * β := by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_left _ l
  have K0' : 0 < β * (x + 1) := Nat.mul_pos (by omega) (by omega)
  have same : (β * β + V) * (d * β) + K = (β * β + (v * β + y)) * (d * β) + β * (x + 1) := by rw [hK, e]
  generalize d * β = D at *
  generalize β * (x + 1) = K' at *
  rcases Nat.lt_trichotomy (v * β + y) V with h | h | h
  · have := Nat.mul_le_mul_right D (show β * β + (v * β + y) + 1 ≤ β * β + V by omega)
    rw [Nat.succ_mul] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_right D (show β * β + V + 1 ≤ β * β + (v * β + y) by omega)
    rw [Nat.succ_mul] at this
    omega

/-- `div_3by1`: the quotient's high limb, its low limb, and the remainder. -/
def div3by1 (β r u1 u0 d v1 v0 : Nat) : Nat × Nat × Nat :=
  let y := v1 * u1 + u0
  let x1 := v0 * u1 / β + y % β
  let x2 := y / β + u1 + x1 / β
  let z := v0 * r + x1 % β
  let q := v1 * r + z / β + x2 % β
  let q1 := (q / β + r + x2 / β) % β
  let s := rest β u0 (q % β) (z % β) d
  let q0 := q % β + s.1
  ((q1 + q0 / β) % β, q0 % β, s.2)

/-- **`div_3by1` divides:** three limbs by one whose top bit is set, where the highest limb is below it. It's `div_2by1` in the base `β²`. -/
theorem div3by1_right {β r u1 u0 d : Nat} (lt : d < β) (norm : β ≤ 2 * d) (hr : r < d) (h1 : u1 < β) (h0 : u0 < β) :
    let p := reciprocalOfPairs β d (reciprocal β d)
    let s := div3by1 β r u1 u0 d p.2 p.1
    s.1 * β + s.2.1 = (r * (β * β) + u1 * β + u0) / d ∧ s.2.2 = (r * (β * β) + u1 * β + u0) % d ∧ s.1 < β ∧ s.2.1 < β := by
  have hβ : 0 < β := by omega
  have hB : 0 < β * β := Nat.mul_pos hβ hβ
  obtain ⟨hv, v0, v1⟩ := reciprocalOfPairs_right lt norm
  -- the same in the base `β²`
  have big := div2by1_right (β := β * β) (u1 := r * β + u1) (u0 := u0 * β) (d := d * β) (Nat.mul_lt_mul_of_pos_right lt hβ)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ norm)
    (by have := Nat.mul_le_mul_right β hr; rw [Nat.succ_mul] at this; omega) (Nat.mul_lt_mul_of_pos_right h0 hβ)
  rw [← hv] at big
  have num : (r * β + u1) * (β * β) + u0 * β = (r * (β * β) + u1 * β + u0) * β := by grind
  rw [num, Nat.mul_div_mul_right _ _ hβ, Nat.mul_mod_mul_right] at big
  simp only at hv v0 v1 ⊢
  generalize (reciprocalOfPairs β d (reciprocal β d)).1 = w0 at *
  generalize (reciprocalOfPairs β d (reciprocal β d)).2 = w1 at *
  generalize r * (β * β) + u1 * β + u0 = N at *
  clear num hv
  simp only [div2by1] at big
  simp only [div3by1]
  -- the product, limb by limb
  have hx := Nat.div_add_mod (w0 * u1) β
  have lx := Nat.mod_lt (w0 * u1) hβ
  generalize w0 * u1 / β = x at *
  generalize w0 * u1 % β = lo at *
  have hy := Nat.div_add_mod (w1 * u1 + u0) β
  generalize (w1 * u1 + u0) / β = y2 at *
  generalize (w1 * u1 + u0) % β = y1 at *
  have hs := Nat.div_add_mod (x + y1) β
  generalize (x + y1) / β = c1 at *
  generalize (x + y1) % β = s1 at *
  have hz := Nat.div_add_mod (w0 * r + s1) β
  have lz := Nat.mod_lt (w0 * r + s1) hβ
  generalize (w0 * r + s1) / β = z2 at *
  generalize (w0 * r + s1) % β = below at *
  have ht := Nat.div_add_mod (y2 + u1 + c1) β
  generalize (y2 + u1 + c1) / β = c2 at *
  generalize (y2 + u1 + c1) % β = s2 at *
  have hq := Nat.div_add_mod (w1 * r + z2 + s2) β
  have lq := Nat.mod_lt (w1 * r + z2 + s2) hβ
  generalize (w1 * r + z2 + s2) / β = q1 at *
  generalize (w1 * r + z2 + s2) % β = q0 at *
  have lb : below * β + lo < β * β := by
    have := Nat.mul_le_mul_right β lz
    rw [Nat.succ_mul] at this; omega
  have product : (w1 * β + w0) * (r * β + u1) + u0 * β = (w1 * r + z2 + c1 + y2) * (β * β) + (below * β + lo) := by
    clear big ht hq
    have a : (w1 * β + w0) * (r * β + u1) + u0 * β + β * s1 = w1 * r * (β * β) + β * (w0 * r + s1) + β * (w1 * u1 + u0) + w0 * u1 := by grind
    have b : β * (β * c1 + s1) = β * (x + y1) := by rw [hs]
    rw [← hz, ← hy, ← hx] at a
    generalize (w1 * β + w0) * (r * β + u1) + u0 * β = P at *
    grind
  have p1 : ((w1 * β + w0) * (r * β + u1) + u0 * β) / (β * β) = w1 * r + z2 + c1 + y2 := (only product lb).1
  have p0 : ((w1 * β + w0) * (r * β + u1) + u0 * β) % (β * β) = below * β + lo := (only product lb).2
  have guess : (w1 * r + z2 + c1 + y2 + (r * β + u1)) % (β * β) = (q1 + r + c2) % β * β + q0 := by
    have e : w1 * r + z2 + c1 + y2 + (r * β + u1) = (q1 + r + c2) * β + q0 := by grind
    have m := Nat.div_add_mod (q1 + r + c2) β
    have l := Nat.mod_lt (q1 + r + c2) hβ
    have : (q1 + r + c2) * β + q0 = (q1 + r + c2) / β * (β * β) + ((q1 + r + c2) % β * β + q0) := by
      generalize (q1 + r + c2) / β = a at *
      generalize (q1 + r + c2) % β = b at *
      rw [← m]; grind
    rw [e]
    refine (only this ?_).2
    have := Nat.mul_le_mul_right β l
    rw [Nat.succ_mul] at this; omega
  rw [p1, p0, guess] at big
  generalize (q1 + r + c2) % β = q1' at *
  -- `rest` in the base `β²` is `rest` of the low limbs
  have low : rest (β * β) (u0 * β) (q1' * β + q0) (below * β + lo) (d * β) = ((rest β u0 q0 below d).1, (rest β u0 q0 below d).2 * β) := by
    have e1 : (q1' * β + q0 + 1) % (β * β) * (d * β) % (β * β) = (q0 + 1) % β * d % β * β := by
      have a : (q1' * β + q0 + 1) % (β * β) % β = (q0 + 1) % β := by
        rw [Nat.mod_mul_left_mod, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod]
      rw [← Nat.mul_assoc, Nat.mul_mod_mul_right, Nat.mul_mod, a, ← Nat.mul_mod, Nat.mod_mul_mod]
    have l := Nat.mod_lt ((q0 + 1) % β * d) hβ
    have e2 : (u0 * β + β * β - (q0 + 1) % β * d % β * β) % (β * β) = (u0 + β - (q0 + 1) % β * d % β) % β * β := by
      rw [← Nat.add_mul, ← Nat.sub_mul, Nat.mul_mod_mul_right]
    simp only [rest, e1, e2]
    generalize (u0 + β - (q0 + 1) % β * d % β) % β = r1 at *
    have e3 : r1 * β > below * β + lo ↔ r1 > below := by
      constructor
      · intro h
        apply Nat.lt_of_not_le
        intro le
        have := Nat.mul_le_mul_right β le
        omega
      · intro h
        have := Nat.mul_le_mul_right β h
        rw [Nat.succ_mul] at this
        omega
    have e4 (x : Nat) : x * β ≥ d * β ↔ x ≥ d := ⟨fun h => Nat.le_of_mul_le_mul_right h hβ, fun h => Nat.mul_le_mul_right _ h⟩
    have e5 : (r1 * β + d * β) % (β * β) = (r1 + d) % β * β := by rw [← Nat.add_mul, Nat.mul_mod_mul_right]
    by_cases big : r1 > below
    · simp only [e3, big, decide_true, ite_true, e5, e4]
      split <;> simp [Nat.sub_mul]
    · simp only [e3, big, decide_false, Bool.false_eq_true, ite_false, e4]
      split <;> simp [Nat.sub_mul]
  rw [low] at big
  generalize rest β u0 q0 below d = s at *
  obtain ⟨more, r'⟩ := s
  simp only [Prod.mk.injEq] at big ⊢
  obtain ⟨b1, b2⟩ := big
  refine ⟨?_, Nat.eq_of_mul_eq_mul_right hβ b2, Nat.mod_lt _ hβ, Nat.mod_lt _ hβ⟩
  rw [← b1]
  have m := Nat.div_add_mod (q0 + more) β
  have l := Nat.mod_lt (q0 + more) hβ
  generalize (q0 + more) / β = a at *
  generalize (q0 + more) % β = b at *
  have m' := Nat.div_add_mod (q1' + a) β
  have l' := Nat.mod_lt (q1' + a) hβ
  generalize (q1' + a) / β = a' at *
  generalize (q1' + a) % β = b' at *
  have : q1' * β + q0 + more = a' * (β * β) + (b' * β + b) := by
    have : q1' * β + q0 + more = (q1' + a) * β + b := by grind
    rw [this, ← m']; grind
  refine ((only this ?_).2).symm
  have := Nat.mul_le_mul_right β l'
  rw [Nat.succ_mul] at this; omega

/-! ## A number of any length -/

/-- `by_limb`'s loops over the limbs, the highest one first: so many times two at once, and then one after the other. -/
def limbLoop (β d v : Nat) : (pairs : Nat) → (r : Nat) → List Nat → List Nat × Nat
  | pairs + 1, r, u1 :: u0 :: us =>
    let p := reciprocalOfPairs β d v
    let s := div3by1 β r u1 u0 d p.2 p.1
    let more := limbLoop β d v pairs s.2.2 us
    (s.1 :: s.2.1 :: more.1, more.2)
  | _, r, u :: us =>
    let s := div2by1 β r u d v
    let more := limbLoop β d v 0 s.2 us
    (s.1 :: more.1, more.2)
  | _, r, [] => ([], r)

theorem value_reverse_cons {β : Nat} (x : Nat) (xs : List Nat) : value β (x :: xs).reverse = value β xs.reverse + β ^ xs.length * x := by
  rw [List.reverse_cons, value_append]; simp [value]

theorem Limbs.reverse {β : Nat} {xs : List Nat} (h : Limbs β xs) : Limbs β xs.reverse := fun x hx => h x (by simpa using hx)

/-- One step of a long division after the other: a quotient `Q` and a remainder `R` of what's above, and those of `R` and what's below. -/
theorem long_step {d A Q R D N X M : Nat} (e : A = Q * d + R) (ih : R * N + X = M * d + D) : A * N + X = (Q * N + M) * d + D := by
  subst e; grind

theorem limbLoop_right {β d : Nat} (lt : d < β) (norm : β ≤ 2 * d) (pairs r : Nat) (us : List Nat) (hr : r < d) (hu : Limbs β us) :
    let s := limbLoop β d (reciprocal β d) pairs r us
    r * β ^ us.length + value β us.reverse = value β s.1.reverse * d + s.2 ∧ s.2 < d ∧ s.1.length = us.length ∧ Limbs β s.1 := by
  have hβ : 0 < β := by omega
  fun_induction limbLoop β d (reciprocal β d) pairs r us with
  | case1 pairs r u1 u0 us p s more ih =>
    obtain ⟨h1, hu⟩ := Limbs.cons.1 hu
    obtain ⟨h0, hu⟩ := Limbs.cons.1 hu
    obtain ⟨q, m, l1, l0⟩ := div3by1_right lt norm hr h1 h0
    have hd : 0 < d := by omega
    obtain ⟨v, l, n, t⟩ : s.2.2 * β ^ us.length + value β us.reverse = value β more.1.reverse * d + more.2 ∧ more.2 < d
      ∧ more.1.length = us.length ∧ Limbs β more.1 := ih (by rw [m]; exact Nat.mod_lt _ hd) hu
    refine ⟨?_, l, by simp [n], Limbs.cons.2 ⟨l1, Limbs.cons.2 ⟨l0, t⟩⟩⟩
    have e : r * (β * β) + u1 * β + u0 = (s.1 * β + s.2.1) * d + s.2.2 := by
      rw [q, m]; exact (Nat.div_add_mod' _ _).symm
    have := long_step e v
    simp only [value_reverse_cons, List.length_cons, n, Nat.pow_succ]
    rw [← show (r * (β * β) + u1 * β + u0) * β ^ us.length + value β us.reverse
      = r * (β ^ us.length * β * β) + (value β us.reverse + β ^ us.length * u0 + β ^ us.length * β * u1) by grind, this]
    grind
  | case2 pairs r u us s more h ih =>
    obtain ⟨h0, hu⟩ := Limbs.cons.1 hu
    have big := div2by1_right lt norm hr h0
    have hd : 0 < d := by omega
    have q : s.1 = (r * β + u) / d := congrArg Prod.fst big
    have m : s.2 = (r * β + u) % d := congrArg Prod.snd big
    obtain ⟨v, l, n, t⟩ : s.2 * β ^ us.length + value β us.reverse = value β more.1.reverse * d + more.2 ∧ more.2 < d
      ∧ more.1.length = us.length ∧ Limbs β more.1 := ih (by rw [m]; exact Nat.mod_lt _ hd) hu
    refine ⟨?_, l, by simp [n], Limbs.cons.2 ⟨?_, t⟩⟩
    · have e : r * β + u = s.1 * d + s.2 := by
        rw [q, m]; exact (Nat.div_add_mod' _ _).symm
      have := long_step e v
      simp only [value_reverse_cons, List.length_cons, n, Nat.pow_succ]
      rw [← show (r * β + u) * β ^ us.length + value β us.reverse = r * (β ^ us.length * β) + (value β us.reverse + β ^ us.length * u) by grind, this]
      grind
    · rw [q, Nat.div_lt_iff_lt_mul hd]
      have := Nat.mul_le_mul_right β hr
      rw [Nat.succ_mul, Nat.mul_comm d] at this
      omega
  | case3 => exact ⟨by simp [value], hr, rfl, .nil⟩

/-- `leading_zeros` of a word that isn't 0. -/
def leading (w d : Nat) : Nat := w - 1 - d.log2

theorem leading_right {w d : Nat} (hd : 0 < d) (lt : d < 2 ^ w) : leading w d < w ∧ d * 2 ^ leading w d < 2 ^ w ∧ 2 ^ w ≤ 2 * (d * 2 ^ leading w d) := by
  have h0 : d ≠ 0 := by omega
  have h1 := Nat.log2_self_le h0
  have h2 := Nat.lt_log2_self (n := d)
  have h3 : d.log2 < w := (Nat.log2_lt h0).2 lt
  have e : 2 ^ w = 2 ^ (d.log2 + 1) * 2 ^ leading w d := by rw [← Nat.pow_add]; congr 1; simp only [leading]; omega
  have pos : 0 < 2 ^ leading w d := Nat.two_pow_pos _
  refine ⟨by simp only [leading]; omega, ?_, ?_⟩
  · rw [e]; exact Nat.mul_lt_mul_of_pos_right h2 pos
  · rw [e, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)

/-- What a limb gets from the one below it when a number is shifted, `below >> 1 >> (w - 1 - s)`, is `below >> (w - s)`, for `s = 0` too, where a word
can't be shifted so far. -/
theorem from_below {w s : Nat} (hs : s < w) (below : Nat) : below >>> 1 >>> (w - 1 - s) = below >>> (w - s) := by
  rw [← Nat.shiftRight_add]; congr 1; omega

/-- `shifted_limb`, for each limb that there is, one more than the number has. -/
def shiftedLimbs (w s : Nat) (a : List Nat) : List Nat := (shlFrom w s 0 a).1 ++ [(shlFrom w s 0 a).2]

theorem shiftedLimbs_right {w s : Nat} (hs : s < w) {a : List Nat} (ha : Limbs (2 ^ w) a) :
    value (2 ^ w) (shiftedLimbs w s a) = value (2 ^ w) a * 2 ^ s ∧ (shiftedLimbs w s a).length = a.length + 1 ∧ Limbs (2 ^ w) (shiftedLimbs w s a) := by
  obtain ⟨v, n, l, t⟩ := shlFrom_right (Nat.le_of_lt hs) ha (Nat.two_pow_pos w)
  refine ⟨?_, by simp [shiftedLimbs, n], Limbs.append.2 ⟨l, Limbs.cons.2 ⟨?_, .nil⟩⟩⟩
  · rw [shiftedLimbs, value_append, n]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    rw [v]; simp
  · exact Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hs))

/-- `digits`: how many limbs a quotient has, or that and a 0 above. -/
def digits (a b : List Nat) : Nat :=
  match a.getLast?, b.getLast? with
  | some x, some y => if b.length ≤ a.length then a.length - b.length + (if x ≥ y then 1 else 0) else 0
  | _, _ => 0

/-- **The quotient has room in so many limbs,** and they aren't more than the number has above the divisor's, and one. (The number may have zeros above.) -/
theorem digits_right {β : Nat} {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) (nb : Normal b) (b0 : b ≠ []) :
    value β a < value β b * β ^ digits a b ∧ (digits a b = 0 ∨ digits a b + b.length ≤ a.length + 1 ∧ b.length ≤ a.length) := by
  obtain ⟨bs, y, rfl⟩ : ∃ bs y, b = bs ++ [y] := ⟨_, _, (List.dropLast_concat_getLast b0).symm⟩
  have hy : y ≠ 0 := by simpa [Normal] using nb
  have hβ : 0 < β := by
    have := (Limbs.cons.1 (Limbs.append.1 hb).2).1
    omega
  have low : β ^ bs.length * y ≤ value β (bs ++ [y]) := by
    rw [value_append]; simp only [value, Nat.mul_zero, Nat.add_zero]; omega
  have low1 : β ^ bs.length ≤ value β (bs ++ [y]) := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy)) low
  rcases List.eq_nil_or_concat a with rfl | ⟨as, x, rfl⟩
  · simp only [digits, List.getLast?_nil, value, Nat.pow_zero, Nat.mul_one, true_or, and_true]
    exact Nat.lt_of_lt_of_le (Nat.pow_pos hβ) low1
  · simp only [digits, List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.length_append, List.length_singleton,
      Nat.add_sub_add_right, Nat.add_le_add_iff_right]
    rw [List.concat_eq_append] at ha
    have la := value_lt (Limbs.append.1 ha).1
    have lx := (Limbs.cons.1 (Limbs.append.1 ha).2).1
    have va : value β (as ++ [x]) = value β as + β ^ as.length * x := by rw [value_append]; simp [value]
    have up : value β (as ++ [x]) < β ^ as.length * (x + 1) := by rw [va, Nat.mul_succ]; omega
    by_cases h : bs.length ≤ as.length
    · have e : β ^ as.length = β ^ bs.length * β ^ (as.length - bs.length) := by rw [← Nat.pow_add]; congr 1; omega
      simp only [h, ite_true, and_true]
      by_cases g : x ≥ y
      · simp only [g, ite_true]
        refine ⟨?_, .inr (by omega)⟩
        have : β ^ as.length * (x + 1) ≤ β ^ as.length * β := Nat.mul_le_mul_left _ lx
        have : β ^ as.length * β = β ^ bs.length * β ^ (as.length - bs.length + 1) := by rw [e, Nat.pow_succ, Nat.mul_assoc]
        have := Nat.mul_le_mul_right (β ^ (as.length - bs.length + 1)) low1
        omega
      · simp only [g, ite_false, Nat.add_zero]
        refine ⟨?_, .inr (by omega)⟩
        have : β ^ as.length * (x + 1) ≤ β ^ as.length * y := Nat.mul_le_mul_left _ (by omega)
        have : β ^ as.length * y = β ^ bs.length * y * β ^ (as.length - bs.length) := by rw [e]; grind
        have := Nat.mul_le_mul_right (β ^ (as.length - bs.length)) low
        omega
    · simp only [h, ite_false, Nat.pow_zero, Nat.mul_one, true_or, and_true]
      have : β ^ as.length * (x + 1) ≤ β ^ as.length * β := Nat.mul_le_mul_left _ lx
      have : β ^ (as.length + 1) ≤ β ^ bs.length := Nat.pow_le_pow_right hβ (by omega)
      rw [Nat.pow_succ] at this
      omega

/-- What the limbs from the `k`-th one on are, for a number that has at most `k + 1`: that one. -/
theorem top_limb {β k : Nat} {ls : List Nat} (hl : Limbs β ls) (hk : k < ls.length) (lt : value β ls < β ^ (k + 1)) :
    value β ls = value β (ls.take k) + β ^ k * ls.getD k 0 := by
  have cut := value_take_drop (β := β) ls k
  have lk : (ls.take k).length = k := by simp; omega
  rw [lk] at cut
  have e : ls.drop k = ls.getD k 0 :: ls.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk]; simp [List.getD, List.getElem?_eq_getElem hk]
  have z : value β (ls.drop (k + 1)) = 0 := by rw [value_drop hl, Nat.div_eq_of_lt lt]
  rw [cut, e, value, z, Nat.mul_zero, Nat.add_zero]

/-- `by_limb`: the limbs shifted for the divisor's top bit to be set, those from the `k`-th one down, which is the first remainder, divided one or two at a
time, and the remainder shifted back. (Each of the quotient's is put where the last limb is that has been read of those that are shifted together, so
that both may be in the same room.) -/
def byLimb (w pairs : Nat) (a : List Nat) (k d : Nat) : List Nat × Nat :=
  let s := leading w d
  let ls := shiftedLimbs w s a
  let q := limbLoop (2 ^ w) (d * 2 ^ s) (reciprocal (2 ^ w) (d * 2 ^ s)) pairs (ls.getD k 0) (ls.take k).reverse
  (q.1.reverse, q.2 >>> s)

/-- **`by_limb` gives the quotient and the remainder,** for numbers of any length and any limb above 0, however many limbs are taken two at a time, where
the quotient has room in `k` limbs. -/
theorem byLimb_right {w : Nat} (pairs : Nat) {a : List Nat} {k d : Nat} (ha : Limbs (2 ^ w) a) (hd : 0 < d) (lt : d < 2 ^ w)
    (hk : k ≤ a.length) (room : value (2 ^ w) a < d * (2 ^ w) ^ k) :
    value (2 ^ w) (byLimb w pairs a k d).1 = value (2 ^ w) a / d ∧ (byLimb w pairs a k d).2 = value (2 ^ w) a % d
      ∧ (byLimb w pairs a k d).1.length = k ∧ Limbs (2 ^ w) (byLimb w pairs a k d).1 := by
  obtain ⟨hs, ltn, norm⟩ := leading_right hd lt
  generalize hsw : leading w d = s at *
  have pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  obtain ⟨v, n, l⟩ := shiftedLimbs_right hs ha
  simp only [byLimb, hsw]
  generalize shiftedLimbs w s a = ls at *
  have small : value (2 ^ w) ls < d * 2 ^ s * (2 ^ w) ^ k := by
    rw [v, Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right room pos
  have cut := top_limb l (k := k) (by omega) (by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.lt_of_lt_of_le small (Nat.mul_le_mul_right _ (Nat.le_of_lt ltn)))
  have top : ls.getD k 0 < d * 2 ^ s := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ w) ^ k)
    rw [Nat.mul_comm _ (d * 2 ^ s)]
    omega
  obtain ⟨e, r, m, q⟩ := limbLoop_right ltn norm pairs _ (ls.take k).reverse top (l.take k).reverse
  generalize limbLoop (2 ^ w) (d * 2 ^ s) (reciprocal (2 ^ w) (d * 2 ^ s)) pairs (ls.getD k 0) (ls.take k).reverse = z at *
  have lk : (ls.take k).length = k := by simp; omega
  rw [List.length_reverse, List.reverse_reverse, lk] at e
  have e : value (2 ^ w) a * 2 ^ s = value (2 ^ w) z.1.reverse * (d * 2 ^ s) + z.2 := by rw [← e, ← v, cut]; grind
  obtain ⟨o, o'⟩ := only e r
  rw [Nat.mul_div_mul_right _ _ pos] at o
  rw [Nat.mul_mod_mul_right] at o'
  refine ⟨o.symm, ?_, by simp [m, lk], q.reverse⟩
  rw [Nat.shiftRight_eq_div_pow, ← o', Nat.mul_div_cancel _ pos]

/-- **`div_limb` and `rem_limb`** ask for as many limbs as the quotient has, or for one more, which are all of the number's or all but one: any number,
zeros above it or not, by any limb above 0. -/
theorem byLimb_digits {w : Nat} {a : List Nat} {d : Nat} (ha : Limbs (2 ^ w) a) (hd : 0 < d) (lt : d < 2 ^ w) :
    value (2 ^ w) a < d * (2 ^ w) ^ digits a [d] ∧ digits a [d] ≤ a.length ∧ a.length ≤ digits a [d] + 1 := by
  obtain ⟨h, k⟩ := digits_right ha (b := [d]) (Limbs.cons.2 ⟨lt, .nil⟩) (by simp [Normal]; omega) (by simp)
  simp only [value, Nat.mul_zero, Nat.add_zero, List.length_singleton] at h k
  refine ⟨h, by omega, ?_⟩
  rcases List.eq_nil_or_concat a with rfl | ⟨as, x, rfl⟩
  · simp
  · simp [digits]

end BigNumbers

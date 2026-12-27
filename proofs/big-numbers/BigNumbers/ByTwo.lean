import BigNumbers.Folded
import BigNumbers.Bits

/-!
# Division by two limbs

N. Möller and T. Granlund's division of three limbs by two with an inverse of one limb ("Improved division by invariant integers", IEEE Transactions on
Computers 60, 2011, Algorithms 5 and 6), by which every limb of a longer division's quotient is found.

| here | in the code | as read |
|---|---|---|
| `two` | `engines/slean-base/src/mag/div.rs` `two` | `f2a9819b` |
| `reciprocal3by2` | `engines/slean-base/src/mag/div.rs` `reciprocal_3by2` | `e5e8ea40` |
| `div3by2` | `engines/slean-base/src/mag/div.rs` `div_3by2` | `1d7c7254` |
| `twoLoop`, `byTwo` | `engines/slean-base/src/mag/div.rs` `by_two` | `2b1bcf69` |
| `divMag` | `engines/slean-base/src/mag/div.rs` `div_mag_into` | `00b088d3` |
| `divMag` | `engines/slean-base/src/mag/div.rs` `rem_mag_into` | `99e1c49f` |
| `divMag` | `engines/slean-base/src/mag/div.rs` `divrem_mag_into` | `459986f8` |
| `divMag` | `engines/slean-base/src/mag/div.rs` `divrem_mag` | `dd3912fc` |
-/

namespace BigNumbers

/-- `two`. -/
def two (β high low : Nat) : Nat := high * β + low

/-- `wrapping_sub(1)`. -/
def lessOne (β v : Nat) : Nat := (v + β - 1) % β

theorem lessOne_is {β v : Nat} (h : 0 < v) (lt : v < β) : lessOne β v = v - 1 := by
  rw [lessOne, show v + β - 1 = v - 1 + β by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `reciprocal_3by2`, on words. -/
def reciprocal3by2 (β d1 d0 : Nat) : Nat :=
  let v := reciprocal β d1
  let s := d1 * v % β + d0
  let (v, p) := if β ≤ s then
      let (v, p) := if s % β ≥ d1 then (lessOne β (lessOne β v), s % β - d1) else (lessOne β v, s % β)
      (v, (p + β - d1) % β)
    else (v, s % β)
  let t := v * d0
  let s := p + t / β
  if β ≤ s then
    let v := lessOne β v
    if two β (s % β) (t % β) ≥ two β d1 d0 then lessOne β v else v
  else v

/-- What `reciprocal_3by2`'s first part leaves: the largest `v` for which `(β + v)·d1 + d0` is below `β²`, and that less `β² - β`. -/
theorem first_part {β d1 d0 : Nat} (lt1 : d1 < β) (norm : β ≤ 2 * d1) (lt0 : d0 < β) :
    let v := reciprocal β d1
    let s := d1 * v % β + d0
    let p := if β ≤ s then
      let (v, p) := if s % β ≥ d1 then (lessOne β (lessOne β v), s % β - d1) else (lessOne β v, s % β)
      (v, (p + β - d1) % β)
    else (v, s % β)
    (β + p.1) * d1 + d0 + β = β * β + p.2 ∧ p.2 < β ∧ β ≤ p.2 + d1 ∧ p.1 < β := by
  obtain ⟨k, hk, k0, k1, hv⟩ := reciprocal_right (by omega) lt1 norm
  simp only
  generalize reciprocal β d1 = v at *
  have hr : d1 * v % β + k = β := by
    have e : d1 * v + β * d1 + k = β * β := by rw [← hk]; grind
    have m := Nat.div_add_mod (d1 * v) β
    have l := Nat.mod_lt (d1 * v) (show 0 < β by omega)
    generalize d1 * v % β = x at *
    generalize d1 * v / β = y at *
    have e : x + k = β * (β - d1 - y) := by
      have : β * (β - d1 - y) = β * β - β * d1 - β * y := by rw [Nat.mul_sub, Nat.mul_sub]
      omega
    have : β - d1 - y = 1 := by
      have h1 : 0 < β - d1 - y := by
        apply Nat.pos_of_ne_zero; intro h; rw [h] at e; omega
      have h2 : ¬ 2 ≤ β - d1 - y := by
        intro h
        have := Nat.mul_le_mul_left β h
        omega
      omega
    rw [this] at e
    omega
  generalize d1 * v % β = x at *
  -- 0 is never too large
  have none : β * d1 + d0 < β * β := by
    have := Nat.mul_le_mul_left β lt1
    rw [Nat.mul_succ] at this; omega
  by_cases over : β ≤ x + d0
  · have e0 : (x + d0) % β = x + d0 - β := by rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt (by omega)]
    have v1 : 0 < v := by
      apply Nat.pos_of_ne_zero; intro h; subst h
      simp only [Nat.add_zero] at hk; omega
    have hk1 : (β + (v - 1)) * d1 + d1 + k = β * β := by
      rw [← hk]; obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; grind
    simp only [over, ite_true, e0, lessOne_is v1 hv]
    by_cases more : x + d0 - β ≥ d1
    · have v2 : 0 < v - 1 := by
        apply Nat.pos_of_ne_zero; intro h; rw [h] at hk1
        simp only [Nat.add_zero] at hk1; omega
      have hk2 : (β + (v - 1 - 1)) * d1 + d1 + d1 + k = β * β := by
        rw [← hk1]; obtain ⟨u, hu⟩ : ∃ u, v - 1 = u + 1 := ⟨v - 1 - 1, by omega⟩
        rw [hu]; simp only [Nat.add_sub_cancel]; grind
      have e1 : (x + d0 - β - d1 + β - d1) % β = x + d0 - d1 - d1 := by
        rw [show x + d0 - β - d1 + β - d1 = x + d0 - d1 - d1 by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [more, ite_true, lessOne_is v2 (show v - 1 < β by omega), e1]
      omega
    · have e1 : (x + d0 - β + β - d1) % β = x + d0 - d1 := by
        rw [show x + d0 - β + β - d1 = x + d0 - d1 by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [more, ite_false, e1]
      omega
  · simp only [over, ite_false, Nat.mod_eq_of_lt (Nat.lt_of_not_le over)]
    omega

/-- **`reciprocal_3by2` is the largest number for which `(β + v)·d` is below `β³`.** -/
theorem reciprocal3by2_right {β d1 d0 : Nat} (lt1 : d1 < β) (norm : β ≤ 2 * d1) (lt0 : d0 < β) :
    ∃ k, (β + reciprocal3by2 β d1 d0) * two β d1 d0 + k = β * β * β ∧ 0 < k ∧ k ≤ two β d1 d0 ∧ reciprocal3by2 β d1 d0 < β := by
  have first := first_part lt1 norm lt0
  simp only [reciprocal3by2] at first ⊢
  generalize (if β ≤ d1 * reciprocal β d1 % β + d0 then _ else _ : Nat × Nat) = vp at *
  obtain ⟨v, p⟩ := vp
  simp only at *
  obtain ⟨f, p1, p2, v1⟩ := first
  have hβ : 0 < β := by omega
  have ht := Nat.div_add_mod (v * d0) β
  have t0 := Nat.mod_lt (v * d0) hβ
  have t1 : v * d0 / β < β := by
    rw [Nat.div_lt_iff_lt_mul hβ]
    exact Nat.mul_lt_mul_of_lt_of_lt v1 lt0
  have tl : v * d0 < β * β := Nat.mul_lt_mul_of_lt_of_lt v1 lt0
  have hD : β * β ≤ 2 * two β d1 d0 := by
    have := Nat.mul_le_mul_right β norm
    simp only [two]; grind
  have hD1 : two β d1 d0 < β * β := by
    have := Nat.mul_le_mul_right β lt1
    rw [Nat.succ_mul] at this
    simp only [two]; omega
  -- the product, from what the first part leaves
  have whole : (β + v) * two β d1 d0 + β * β = β * β * β + β * p + v * d0 := by
    have : (β + v) * two β d1 d0 = β * ((β + v) * d1 + d0) + v * d0 := by simp only [two]; grind
    have g : β * ((β + v) * d1 + d0 + β) = β * (β * β + p) := by rw [f]
    rw [this]; grind
  have sub {v : Nat} (h : 0 < v) : (β + (v - 1)) * two β d1 d0 + two β d1 d0 = (β + v) * two β d1 d0 := by
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; grind
  -- 0 is never too large
  have none : (β + 0) * two β d1 d0 < β * β * β := by
    rw [Nat.add_zero, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hD1 hβ
  have hD2 : β * d1 ≤ two β d1 d0 := by simp only [two]; rw [Nat.mul_comm]; omega
  have p2' : β * β ≤ β * p + β * d1 := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ p2
  have p1' : β * p + β ≤ β * β := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ p1
  generalize v * d0 / β = t at *
  generalize v * d0 % β = l at *
  generalize two β d1 d0 = D at *
  by_cases over : β ≤ p + t
  · have e : (p + t) % β = p + t - β := by rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt (by omega)]
    have y : two β (p + t - β) l + β * β = β * p + (β * t + l) := by
      obtain ⟨c, hc⟩ : ∃ c, p + t = c + β := ⟨p + t - β, by omega⟩
      have : β * (p + t) = β * (c + β) := by rw [hc]
      simp only [two, hc, Nat.add_sub_cancel]; grind
    simp only [over, ite_true, e]
    generalize two β (p + t - β) l = Y at *
    have v1' : 0 < v := by
      apply Nat.pos_of_ne_zero; intro h; subst h
      omega
    have s1 := sub v1'
    simp only [lessOne_is v1' v1]
    by_cases more : Y ≥ D
    · have v2 : 0 < v - 1 := by
        apply Nat.pos_of_ne_zero; intro h; rw [h] at s1
        omega
      have s2 := sub v2
      simp only [more, ite_true, lessOne_is v2 (show v - 1 < β by omega)]
      exact ⟨2 * D - Y, by omega, by omega, by omega, by omega⟩
    · simp only [more, ite_false]
      exact ⟨D - Y, by omega, by omega, by omega, by omega⟩
  · simp only [over, ite_false]
    have : β * (p + t) + β ≤ β * β := by
      have := Nat.mul_le_mul_left β (Nat.lt_of_not_le over)
      rw [Nat.mul_succ] at this; exact this
    rw [Nat.mul_add] at this
    exact ⟨β * β - β * p - (β * t + l), by omega, by omega, by omega, v1⟩

/-- `div_3by2`, on words and pairs of them. -/
def div3by2 (β u u0 d1 d0 v : Nat) : Nat × Nat :=
  let u2 := u / β
  let u1 := u % β
  let d := two β d1 d0
  let below := (v * u2 + u1) % β
  let q := ((v * u2 + u1) / β + u2) % β
  let r := two β ((u1 + β - q * d1 % β) % β) u0
  let r := (r + β * β - q * d0) % (β * β)
  let r := (r + β * β - d) % (β * β)
  let same := decide (r / β ≥ below)
  let r := (r + if same then d else 0) % (β * β)
  let q := (q + (!same).toNat) % β
  if r ≥ d then ((q + 1) % β, r - d) else (q, r)

/-- A difference that wraps around, in integers. -/
theorem sub_mod {n a b : Nat} (h : b ≤ a + n) : ∃ c : Int, (((a + n - b) % n : Nat) : Int) = a - b + n * c := by
  have m := Nat.div_add_mod (a + n - b) n
  refine ⟨1 - ((a + n - b) / n : Nat), ?_⟩
  generalize (a + n - b) / n = y at *
  generalize (a + n - b) % n = x at *
  have : ((n * y : Nat) : Int) + x = a + n - b := by omega
  push_cast at this
  rw [Int.mul_sub]
  omega

/-- **`div_3by2` divides:** three limbs by two whose top bit is set, where the two highest ones are below the divisor. -/
theorem div3by2_right {β u u0 d1 d0 v k : Nat} (lt1 : d1 < β) (norm : β ≤ 2 * d1) (lt0 : d0 < β) (hu : u < two β d1 d0) (h0 : u0 < β)
    (hv : (β + v) * two β d1 d0 + k = β * β * β) (k0 : 0 < k) (k1 : k ≤ two β d1 d0) :
    div3by2 β u u0 d1 d0 v = ((u * β + u0) / two β d1 d0, (u * β + u0) % two β d1 d0) := by
  have hβ : 0 < β := by omega
  have hB : 0 < β * β := Nat.mul_pos hβ hβ
  have hD : β * β ≤ 2 * two β d1 d0 := by
    have := Nat.mul_le_mul_right β norm
    simp only [two]; grind
  have hD1 : two β d1 d0 < β * β := by
    have := Nat.mul_le_mul_right β lt1
    rw [Nat.succ_mul] at this
    simp only [two]; omega
  have hD0 : two β d1 d0 = d1 * β + d0 := rfl
  -- the highest two limbs of the number, and the quotient's first guess
  have cu := Nat.div_add_mod u β
  have l1 := Nat.mod_lt u hβ
  generalize hu2 : u / β = u2 at *
  generalize hu1 : u % β = u1 at *
  have hm := Nat.div_add_mod (v * u2 + u1) β
  have hq0 := Nat.mod_lt (v * u2 + u1) hβ
  generalize hp1 : (v * u2 + u1) / β = p1 at *
  generalize hbelow : (v * u2 + u1) % β = q0 at *
  generalize hq1 : p1 + u2 = q1 at *
  have guess : β * q1 + q0 = (β + v) * u2 + u1 := by rw [← hq1]; grind
  generalize hDD : two β d1 d0 = D at *
  have q1lt : q1 < β := by
    -- `β` times the guess is at most `(β + v)·u`
    have a : β * ((β + v) * u2 + u1) ≤ (β + v) * u := by
      have : (β + v) * u = β * ((β + v) * u2 + u1) + v * u1 := by rw [← cu]; grind
      omega
    have b : (β + v) * u ≤ (β + v) * D := Nat.mul_le_mul_left _ (Nat.le_of_lt hu)
    have c : β * ((β + v) * u2 + u1) < β * (β * β) := by rw [← Nat.mul_assoc]; omega
    have c := Nat.lt_of_mul_lt_mul_left c
    apply Nat.lt_of_mul_lt_mul_left (a := β)
    omega
  -- in integers: what the guess and one more leave, times `β`
  have key : (β : Int) * ((u * β + u0 : Int) - (q1 + 1) * D) = u2 * k + u1 * (β * β - D) + u0 * β + q0 * D - β * D := by
    have a : (β * q1 + q0 : Int) = (β + v) * u2 + u1 := by exact_mod_cast guess
    have b : ((β + v) * D + k : Int) = β * β * β := by exact_mod_cast hv
    have c : (β * u2 + u1 : Int) = u := by exact_mod_cast cu
    have e : (β : Int) * ((u * β + u0 : Int) - (q1 + 1) * D) = β * β * u + β * u0 - (β * q1) * D - β * D := by grind
    rw [e, show (β * q1 : Int) = (β + v) * u2 + u1 - q0 by omega, ← c]
    have : (u2 * k : Int) = u2 * (β * β * β - (β + v) * D) := by rw [← b]; grind
    rw [this]; grind
  have p1 : (0 : Int) ≤ u2 * k := by exact_mod_cast Nat.zero_le _
  have p2 : (0 : Int) ≤ u1 * (β * β - D) := Int.mul_nonneg (by omega) (by have : ((β * β : Nat) : Int) = β * β := by push_cast; rfl
                                                                          omega)
  have p3 : (0 : Int) ≤ u0 * β := by exact_mod_cast Nat.zero_le _
  have p4 : (0 : Int) ≤ q0 * D := by exact_mod_cast Nat.zero_le _
  have hBi : ((β * β : Nat) : Int) = β * β := by push_cast; rfl
  have low : -(D : Int) ≤ (u * β + u0 : Int) - (q1 + 1) * D := by
    apply Int.le_of_mul_le_mul_left (a := β) _ (by omega)
    rw [key]
    have : (β : Int) * -D = -(β * D) := by grind
    omega
  have low' : (q0 : Int) * β - β * β < (u * β + u0 : Int) - (q1 + 1) * D := by
    apply Int.lt_of_mul_lt_mul_left (a := β) _ (by omega)
    rw [key]
    have : (0 : Int) < (β - q0) * (β * β - D) := Int.mul_pos (by omega) (by omega)
    grind
  have high (m : (q0 : Int) * β ≤ (u * β + u0 : Int) - (q1 + 1) * D) (z : 0 ≤ (u * β + u0 : Int) - (q1 + 1) * D) :
      (u * β + u0 : Int) - (q1 + 1) * D < β * β - D := by
    generalize (u * β + u0 : Int) - (q1 + 1) * D = R at *
    obtain ⟨e, he⟩ : ∃ e : Int, (β * β - D : Int) = e := ⟨_, rfl⟩
    have e0 : 0 < e := by omega
    rw [he] at key ⊢
    have hDe : (D : Int) = β * β - e := by omega
    have b : ((β + v) * D + k : Int) = β * β * β := by exact_mod_cast hv
    have c : (β * u2 + u1 : Int) = u := by exact_mod_cast cu
    have k1' : (k : Int) ≤ D := by exact_mod_cast k1
    -- `R` times what `D` is less than `β²`
    have more : R * e ≤ β * (u2 * k) + β * u1 * e + β * β * u0 - β * β * D := by
      have a : (β : Int) * (β * R) = β * (u2 * k + u1 * e + u0 * β + q0 * D - β * D) := by rw [key]
      have g : (q0 * β : Int) * D ≤ R * D := Int.mul_le_mul_of_nonneg_right m (by omega)
      rw [hDe] at a g ⊢
      grind
    by_cases v0 : v = 0
    · -- then `D` is so large that the guess is too large
      exfalso
      subst v0
      have ke : (k : Int) = β * e := by rw [hDe] at b; grind
      have small : e < β := by
        apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega)
        omega
      have a1 : (β : Int) * (u2 * k) + β * u1 * e = β * e * u := by rw [ke, ← c]; grind
      have a2 : (β * e : Int) * u ≤ β * e * (D - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
      have a3 : (β * β : Int) * u0 ≤ β * β * (β - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have a4 : (β * D : Int) * e ≤ β * D * (β - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
      have a5 : (0 : Int) ≤ R * e := Int.mul_nonneg z (by omega)
      have a6 : (β : Int) * e * (D - 1) + β * β * (β - 1) - β * β * D < 0 := by
        have : (β : Int) * e * (D - 1) + β * β * (β - 1) - β * β * D = (β * D * e - β * D * (β - 1)) - β * D - β * e + β * β * β - β * β := by grind
        rw [this]
        have : (β * D + β * e : Int) = β * β * β := by rw [← Int.mul_add, hDe]; grind
        omega
      omega
    · -- `β²` is less than `e·(β + 1)`
      have a1 : (β * β : Int) < e * (β + 1) := by
        have : ((β + 1 : Int)) * D ≤ (β + v) * D := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have g : (β + 1 : Int) * D + e * (β + 1) = β * β * β + β * β := by rw [hDe]; grind
        omega
      have a2 : (β : Int) * (u2 * k) ≤ (D - 1 - u1) * D := by
        have g : (β * u2 : Int) * k ≤ (β * u2) * D := Int.mul_le_mul_of_nonneg_left k1' (by exact_mod_cast Nat.zero_le _)
        have h : (β * u2 : Int) * D ≤ (D - 1 - u1) * D := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have : (β : Int) * (u2 * k) = β * u2 * k := by grind
        omega
      have a3 : (β * β : Int) * u0 ≤ β * β * (β - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have a4 : (β * β : Int) * (β - 1 - u1) ≤ e * (β + 1) * (β - 1 - u1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      apply Int.lt_of_mul_lt_mul_right (a := e) _ (by omega)
      have : (D - 1 - u1 : Int) * D + β * u1 * e + β * β * (β - 1) - β * β * D - e * e = β * β * (β - 1 - u1) - e * (β + 1) * (β - 1 - u1) - β * β := by
        rw [hDe]; grind
      omega
  -- which number `r` is
  simp only [div3by2, hu2, hu1, hDD, hbelow, hp1, hq1, Nat.mod_eq_of_lt q1lt]
  have word : ∃ c : Int, (((two β ((u1 + β - q1 * d1 % β) % β) u0 + β * β - q1 * d0) % (β * β) + β * β - D) % (β * β) : Nat)
      = (u * β + u0 : Int) - (q1 + 1) * D + β * β * c := by
    have s0 : q1 * d0 < β * β := Nat.mul_lt_mul_of_lt_of_lt q1lt lt0
    have l := Nat.mod_lt (q1 * d1) hβ
    have m := Nat.div_add_mod (q1 * d1) β
    obtain ⟨c1, h1⟩ := sub_mod (n := β) (a := u1) (b := q1 * d1 % β) (by omega)
    generalize hx : (u1 + β - q1 * d1 % β) % β = x at *
    obtain ⟨c2, h2⟩ := sub_mod (n := β * β) (a := two β x u0) (b := q1 * d0) (by omega)
    generalize (two β x u0 + β * β - q1 * d0) % (β * β) = y at *
    obtain ⟨c3, h3⟩ := sub_mod (n := β * β) (a := y) (b := D) (by omega)
    generalize q1 * d1 % β = m0 at *
    generalize q1 * d1 / β = m1 at *
    have m : (β * m1 + m0 : Int) = q1 * d1 := by exact_mod_cast m
    refine ⟨c1 + m1 + c2 + c3 - u2, ?_⟩
    rw [h3, h2, ← hDD]
    have c : (β * u2 + u1 : Int) = u := by exact_mod_cast cu
    simp only [two]
    push_cast
    rw [h1, ← c, show (m0 : Int) = q1 * d1 - β * m1 by omega]
    grind
  obtain ⟨c, word⟩ := word
  have rlt := Nat.mod_lt ((two β ((u1 + β - q1 * d1 % β) % β) u0 + β * β - q1 * d0) % (β * β) + β * β - D) hB
  generalize ((two β ((u1 + β - q1 * d1 % β) % β) u0 + β * β - q1 * d0) % (β * β) + β * β - D) % (β * β) = r at *
  have hU : (u * β + u0 : Int) = (u * β + u0 : Nat) := by push_cast; rfl
  have hP : ((q1 + 1) * D : Int) = ((q1 + 1) * D : Nat) := by push_cast; rfl
  have p0 : q1 * D + D = (q1 + 1) * D := (Nat.succ_mul q1 D).symm
  have p5 : (q1 + 1) * D + D = (q1 + 2) * D := (Nat.succ_mul (q1 + 1) D).symm
  have q_lt : (u * β + u0) / D < β := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := Nat.mul_le_mul_right β hu
    rw [Nat.succ_mul, Nat.mul_comm D] at this
    omega
  have below_top : q0 * β < β * β := Nat.mul_lt_mul_of_pos_right hq0 hβ
  have same : r / β ≥ q0 ↔ q0 * β ≤ r := Nat.le_div_iff_mul_le hβ
  rw [← hBi] at low' high word
  rw [hP, hU] at low low' high word
  have hq0β : ((q0 * β : Nat) : Int) = q0 * β := by push_cast; rfl
  rw [← hq0β] at low' high
  clear key p1 p2 p3 p4 hBi hU hP guess hm cu hv
  generalize u * β + u0 = U at *
  generalize hPd : (q1 + 1) * D = P at *
  generalize β * β = B at *
  by_cases neg : (U : Int) - P < 0
  · -- one too many: `r` passed 0
    have c1 : c = 1 := by
      have h1 : c < 2 := by
        apply Int.lt_of_mul_lt_mul_left (a := (B : Int)) _ (by omega)
        omega
      have h2 : 0 < c := by
        apply Int.lt_of_mul_lt_mul_left (a := (B : Int)) _ (by omega)
        omega
      omega
    subst c1
    have big : q0 * β ≤ r := by omega
    have s3 : (r + D) % B = r + D - B := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have s4 : ¬ (r + D - B ≥ D) := by omega
    obtain ⟨o, o'⟩ := only (n := U) (d := D) (a := q1) (b := r + D - B) (by omega) (by omega)
    simp [same, big, s3, s4, o, o', Nat.mod_eq_of_lt q1lt]
  · have c0 : c = 0 := by
      have lt : (U : Int) - P < B := by
        by_cases m : ((q0 * β : Nat) : Int) ≤ U - P
        · have := high m (by omega); omega
        · omega
      have h1 : c < 1 := by
        apply Int.lt_of_mul_lt_mul_left (a := (B : Int)) _ (by omega)
        omega
      have h2 : -1 < c := by
        apply Int.lt_of_mul_lt_mul_left (a := (B : Int)) _ (by omega)
        omega
      omega
    subst c0
    by_cases big : q0 * β ≤ r
    · -- the guess was right, and the second step takes the first one back
      have small := high (by omega) (by omega)
      obtain ⟨o, o'⟩ := only (n := U) (d := D) (a := q1 + 1) (b := r) (by rw [hPd]; omega) (by omega)
      have s3 : (r + D) % B = r + D := Nat.mod_eq_of_lt (by omega)
      simp [same, big, s3, o, o', Nat.mod_eq_of_lt (show q1 + 1 < β by omega)]
    · have s3 : r % B = r := Nat.mod_eq_of_lt rlt
      by_cases more : r ≥ D
      · -- one too few
        obtain ⟨o, o'⟩ := only (n := U) (d := D) (a := q1 + 2) (b := r - D) (by omega) (by omega)
        simp [same, big, s3, more, o, o', Nat.mod_eq_of_lt (show q1 + 2 < β by omega)]
      · obtain ⟨o, o'⟩ := only (n := U) (d := D) (a := q1 + 1) (b := r) (by rw [hPd]; omega) (by omega)
        simp [same, big, s3, more, o, o', Nat.mod_eq_of_lt (show q1 + 1 < β by omega)]

/-- `by_two`'s loop over the limbs, the highest one first. -/
def twoLoop (β d1 d0 v : Nat) : (r : Nat) → List Nat → List Nat × Nat
  | r, u :: us =>
    let s := div3by2 β r u d1 d0 v
    let more := twoLoop β d1 d0 v s.2 us
    (s.1 :: more.1, more.2)
  | r, [] => ([], r)

theorem twoLoop_right {β d1 d0 : Nat} (lt1 : d1 < β) (norm : β ≤ 2 * d1) (lt0 : d0 < β) (r : Nat) (us : List Nat) (hr : r < two β d1 d0)
    (hu : Limbs β us) :
    let s := twoLoop β d1 d0 (reciprocal3by2 β d1 d0) r us
    r * β ^ us.length + value β us.reverse = value β s.1.reverse * two β d1 d0 + s.2 ∧ s.2 < two β d1 d0 ∧ s.1.length = us.length ∧ Limbs β s.1 := by
  have hd : 0 < two β d1 d0 := by omega
  obtain ⟨k, hk, k0, k1, _⟩ := reciprocal3by2_right lt1 norm lt0
  induction us generalizing r with
  | nil => exact ⟨by simp [twoLoop, value], hr, rfl, .nil⟩
  | cons u us ih =>
    obtain ⟨h0, hu⟩ := Limbs.cons.1 hu
    have big := div3by2_right lt1 norm lt0 hr h0 hk k0 k1
    have q : (div3by2 β r u d1 d0 (reciprocal3by2 β d1 d0)).1 = (r * β + u) / two β d1 d0 := congrArg Prod.fst big
    have m : (div3by2 β r u d1 d0 (reciprocal3by2 β d1 d0)).2 = (r * β + u) % two β d1 d0 := congrArg Prod.snd big
    obtain ⟨v, l, n, t⟩ := ih (div3by2 β r u d1 d0 (reciprocal3by2 β d1 d0)).2 (by rw [m]; exact Nat.mod_lt _ hd) hu
    simp only [twoLoop]
    generalize div3by2 β r u d1 d0 (reciprocal3by2 β d1 d0) = s at *
    generalize twoLoop β d1 d0 (reciprocal3by2 β d1 d0) s.2 us = more at *
    refine ⟨?_, l, by simp [n], Limbs.cons.2 ⟨?_, t⟩⟩
    · have e : r * β + u = s.1 * two β d1 d0 + s.2 := by
        rw [q, m]; exact (Nat.div_add_mod' _ _).symm
      have := long_step e v
      simp only [value_reverse_cons, List.length_cons, n, Nat.pow_succ]
      rw [← show (r * β + u) * β ^ us.length + value β us.reverse = r * (β ^ us.length * β) + (value β us.reverse + β ^ us.length * u) by grind, this]
      grind
    · rw [q, Nat.div_lt_iff_lt_mul hd]
      have := Nat.mul_le_mul_right β hr
      rw [Nat.succ_mul, Nat.mul_comm (two β d1 d0)] at this
      omega

/-- `leading_zeros` of a pair of words of which the higher one isn't 0 are that one's. (A shift of the pair by so many is one of both limbs.) -/
theorem leading_two {w d1 d0 : Nat} (h1 : 0 < d1) (lt1 : d1 < 2 ^ w) (lt0 : d0 < 2 ^ w) : leading (2 * w) (two (2 ^ w) d1 d0) = leading w d1 := by
  have e : (two (2 ^ w) d1 d0).log2 = d1.log2 + w := by
    have h0 : d1 ≠ 0 := by omega
    have pos := Nat.two_pow_pos w
    have hD : two (2 ^ w) d1 d0 ≠ 0 := by have := Nat.le_mul_of_pos_right d1 pos; simp only [two]; omega
    rw [Nat.log2_eq_iff hD]
    have a := Nat.mul_le_mul_right (2 ^ w) (Nat.log2_self_le h0)
    have b := Nat.mul_le_mul_right (2 ^ w) (Nat.lt_log2_self (n := d1))
    rw [Nat.succ_mul] at b
    rw [Nat.pow_add, show d1.log2 + w + 1 = d1.log2 + 1 + w by omega, Nat.pow_add]
    simp only [two]; omega
  have := (Nat.log2_lt (by omega)).2 lt1
  simp only [leading, e]; omega

/-- The two limbs from the `k`-th one on, for a number that has at most `k + 2`. -/
theorem top_two {β k : Nat} {ls : List Nat} (hl : Limbs β ls) (hk : k + 1 < ls.length) (lt : value β ls < β ^ (k + 2)) :
    value β ls = value β (ls.take k) + β ^ k * two β (ls.getD (k + 1) 0) (ls.getD k 0) := by
  have cut := value_take_drop (β := β) ls k
  have lk : (ls.take k).length = k := by simp; omega
  rw [lk] at cut
  have ld : (ls.drop k).length = ls.length - k := by simp
  have low : value β (ls.drop k) < β ^ (1 + 1) := by
    rw [value_drop hl]
    have hβ : 0 < β := by
      apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.zero_pow (by omega)] at lt; omega
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hβ), ← Nat.pow_add, show 1 + 1 + k = k + 2 by omega]
    exact lt
  have t := top_limb (hl.drop k) (k := 1) (by omega) low
  have e0 : (ls.drop k).getD 1 0 = ls.getD (k + 1) 0 := by simp [List.getD, List.getElem?_drop]
  have e1 : value β ((ls.drop k).take 1) = ls.getD k 0 := by
    rw [List.drop_eq_getElem_cons (show k < ls.length by omega), List.take_succ_cons, List.take_zero]
    simp [value, List.getD, List.getElem?_eq_getElem (show k < ls.length by omega)]
  rw [cut, t, e0, e1]; simp only [two, Nat.pow_one]; grind

/-- `by_two`: as `by_limb`, with the two limbs above the `k`-th one for the first remainder. -/
def byTwo (w : Nat) (a : List Nat) (k d1 d0 : Nat) : List Nat × Nat :=
  let D := two (2 ^ w) d1 d0
  let s := leading (2 * w) D
  let ls := shiftedLimbs w s a
  let d := D * 2 ^ s
  let e1 := d / 2 ^ w
  let e0 := d % 2 ^ w
  let q := twoLoop (2 ^ w) e1 e0 (reciprocal3by2 (2 ^ w) e1 e0) (two (2 ^ w) (ls.getD (k + 1) 0) (ls.getD k 0)) (ls.take k).reverse
  (q.1.reverse, q.2 >>> s)

/-- **`by_two` gives the quotient and the remainder,** for numbers of any length and any two limbs of which the higher one isn't 0, where the quotient has
room in `k` limbs. -/
theorem byTwo_right {w : Nat} {a : List Nat} {k d1 d0 : Nat} (ha : Limbs (2 ^ w) a) (h1 : 0 < d1) (lt1 : d1 < 2 ^ w) (lt0 : d0 < 2 ^ w)
    (hk : k + 1 ≤ a.length) (room : value (2 ^ w) a < two (2 ^ w) d1 d0 * (2 ^ w) ^ k) :
    value (2 ^ w) (byTwo w a k d1 d0).1 = value (2 ^ w) a / two (2 ^ w) d1 d0 ∧ (byTwo w a k d1 d0).2 = value (2 ^ w) a % two (2 ^ w) d1 d0
      ∧ (byTwo w a k d1 d0).1.length = k ∧ Limbs (2 ^ w) (byTwo w a k d1 d0).1 := by
  obtain ⟨hs, ltn, norm⟩ := leading_right h1 lt1
  simp only [byTwo, leading_two h1 lt1 lt0]
  generalize leading w d1 = s at *
  have pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  obtain ⟨v, n, l⟩ := shiftedLimbs_right hs ha
  generalize shiftedLimbs w s a = ls at *
  generalize hD : two (2 ^ w) d1 d0 = D at *
  have hD0 : 0 < D := by have := Nat.le_mul_of_pos_right d1 hβ; simp only [two] at hD; omega
  -- the divisor's two limbs, shifted
  have e : two (2 ^ w) (D * 2 ^ s / 2 ^ w) (D * 2 ^ s % 2 ^ w) = D * 2 ^ s := Nat.div_add_mod' _ _
  have f0 : D * 2 ^ s % 2 ^ w < 2 ^ w := Nat.mod_lt _ hβ
  have f1 : D * 2 ^ s / 2 ^ w < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul hβ, ← hD]
    have a := Nat.mul_le_mul_right (2 ^ w) ltn
    have : 2 ^ s ∣ 2 ^ w := Nat.pow_dvd_pow 2 (Nat.le_of_lt hs)
    obtain ⟨c, hc⟩ := this
    have b : d1 * 2 ^ s + 2 ^ s ≤ 2 ^ w := by
      have : d1 < c := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ s)
        rw [Nat.mul_comm c, ← hc]; exact ltn
      have := Nat.mul_le_mul_right (2 ^ s) this
      rw [Nat.succ_mul, Nat.mul_comm c, ← hc] at this
      exact this
    have c := Nat.mul_le_mul_right (2 ^ w) b
    have d := Nat.mul_lt_mul_of_pos_right lt0 pos
    simp only [two]; grind
  have f2 : 2 ^ w ≤ 2 * (D * 2 ^ s / 2 ^ w) := by
    have : d1 * 2 ^ s ≤ D * 2 ^ s / 2 ^ w := by
      rw [Nat.le_div_iff_mul_le hβ, ← hD]; simp only [two]; grind
    omega
  generalize D * 2 ^ s / 2 ^ w = e1 at *
  generalize D * 2 ^ s % 2 ^ w = e0 at *
  have ltD : D * 2 ^ s < 2 ^ w * 2 ^ w := by
    have := Nat.mul_le_mul_right (2 ^ w) f1
    rw [Nat.succ_mul] at this
    rw [← e]; simp only [two]; omega
  have small : value (2 ^ w) ls < D * 2 ^ s * (2 ^ w) ^ k := by
    rw [v, Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right room pos
  have cut := top_two l (k := k) (by omega) (by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm ((2 ^ w) ^ k)]
    exact Nat.lt_of_lt_of_le small (Nat.mul_le_mul_right _ (Nat.le_of_lt ltD)))
  have top : two (2 ^ w) (ls.getD (k + 1) 0) (ls.getD k 0) < two (2 ^ w) e1 e0 := by
    rw [e]
    apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ w) ^ k)
    rw [Nat.mul_comm _ (D * 2 ^ s)]
    omega
  obtain ⟨m, r, c, q⟩ := twoLoop_right f1 f2 f0 _ (ls.take k).reverse top (l.take k).reverse
  generalize twoLoop (2 ^ w) e1 e0 (reciprocal3by2 (2 ^ w) e1 e0) (two (2 ^ w) (ls.getD (k + 1) 0) (ls.getD k 0)) (ls.take k).reverse = z at *
  have lk : (ls.take k).length = k := by simp; omega
  rw [List.length_reverse, List.reverse_reverse, lk] at m
  rw [e] at m r
  have m : value (2 ^ w) a * 2 ^ s = value (2 ^ w) z.1.reverse * (D * 2 ^ s) + z.2 := by rw [← m, ← v, cut]; grind
  obtain ⟨o, o'⟩ := only m r
  rw [Nat.mul_div_mul_right _ _ pos] at o
  rw [Nat.mul_mod_mul_right] at o'
  refine ⟨o.symm, ?_, by simp [c, lk], q.reverse⟩
  rw [Nat.shiftRight_eq_div_pow, ← o', Nat.mul_div_cancel _ pos]

/-! ## By any number of limbs -/

/-- `div_mag_into`, `rem_mag_into` and `divrem_mag_into` past their first question ([`divMag`]): a number whose quotient has no limbs
is what's left; the others are divided by one limb (two of the quotient's at a time from eight on), by two, or by more, as `long` does. The remainder by
one limb is `one`'s: where it's asked for alone that's `remLimb`. -/
def divLimbs (w : Nat) (one : List Nat → Nat → Nat) (long : List Nat → List Nat → List Nat × List Nat) (a b : List Nat) : List Nat × List Nat :=
  let k := digits a b
  if k = 0 then ([], a) else
  match b with
  | [d] => let r := byLimb w (if k < 8 then 0 else k / 2) a k d; (norm r.1, norm [one a d])
  | [d0, d1] => let r := byTwo w a k d1 d0; (norm r.1, norm [r.2 % 2 ^ w, r.2 / 2 ^ w])
  | _ => let r := long a b; (norm r.1, norm r.2)

/-- What's asked of `one`; `remLimb_right` has it, and so does what `byLimb` leaves (`byLimb_rest`). -/
def LeavesByOne (w : Nat) (one : List Nat → Nat → Nat) : Prop := ∀ a d, Limbs (2 ^ w) a → 0 < d → d < 2 ^ w → one a d = value (2 ^ w) a % d

theorem byLimb_rest {w : Nat} (pairs : Nat → Nat) : LeavesByOne w fun a d => (byLimb w (pairs (digits a [d])) a (digits a [d]) d).2 := by
  intro a d ha hd lt
  obtain ⟨room, hk, _⟩ := byLimb_digits ha hd lt
  exact (byLimb_right _ ha hd lt hk room).2.1

theorem divLimbs_right {w : Nat} {one : List Nat → Nat → Nat} (ho : LeavesByOne w one) {long : List Nat → List Nat → List Nat × List Nat} {a b : List Nat}
    (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (nb : Normal b) (b0 : b ≠ [])
    (hl : 2 < b.length → 0 < digits a b → value (2 ^ w) (long a b).1 = value (2 ^ w) a / value (2 ^ w) b ∧ value (2 ^ w) (long a b).2 = value (2 ^ w) a % value (2 ^ w) b) :
    value (2 ^ w) (divLimbs w one long a b).1 = value (2 ^ w) a / value (2 ^ w) b
      ∧ value (2 ^ w) (divLimbs w one long a b).2 = value (2 ^ w) a % value (2 ^ w) b := by
  obtain ⟨room, hk⟩ := digits_right ha hb nb b0
  simp only [divLimbs]
  generalize digits a b = k at *
  split
  · rename_i h
    subst h
    rw [Nat.pow_zero, Nat.mul_one] at room
    rw [Nat.div_eq_of_lt room, Nat.mod_eq_of_lt room]
    exact ⟨rfl, rfl⟩
  · rename_i k0
    split
    · rename_i d
      obtain ⟨hd, _⟩ := Limbs.cons.1 hb
      have d0 : 0 < d := by have : d ≠ 0 := by simpa [Normal] using nb
                            omega
      simp only [value, Nat.mul_zero, Nat.add_zero, List.length_singleton] at room hk ⊢
      obtain ⟨q, _⟩ := byLimb_right (if k < 8 then 0 else k / 2) ha d0 hd (by omega) room
      rw [value_norm, value_norm, q, ho a d ha d0 hd]
      simp [value]
    · rename_i d0 d1
      obtain ⟨h0, hd⟩ := Limbs.cons.1 hb
      obtain ⟨h1, _⟩ := Limbs.cons.1 hd
      have d1' : 0 < d1 := by have : d1 ≠ 0 := by simpa [Normal] using nb
                              omega
      have e : value (2 ^ w) [d0, d1] = two (2 ^ w) d1 d0 := by simp only [value, two]; grind
      rw [e] at room ⊢
      simp only [List.length_cons, List.length_nil] at hk
      obtain ⟨q, r, _⟩ := byTwo_right ha d1' h1 h0 (by omega) room
      rw [value_norm, value_norm, q, ← r]
      refine ⟨rfl, ?_⟩
      simp only [value, Nat.mul_zero, Nat.add_zero]
      exact Nat.mod_add_div _ _
    · rename_i h1 h2
      rw [value_norm, value_norm]
      refine hl ?_ (Nat.pos_of_ne_zero k0)
      match b, b0, h1, h2 with
      | [d], _, h1, _ => exact absurd rfl (h1 d)
      | [d0, d1], _, _, h2 => exact absurd rfl (h2 d0 d1)
      | _ :: _ :: _ :: _, _, _, _ => simp

/-- `div_mag_into`, `rem_mag_into` and `divrem_mag_into`, which give the quotient alone, the remainder alone and both: by a power of two a shift and the
bits below it. -/
def divMag (w : Nat) (one : List Nat → Nat → Nat) (long : List Nat → List Nat → List Nat × List Nat) (a b : List Nat) : List Nat × List Nat :=
  match log2Exact w b with
  | some k => (shrMag w a k, lowMag w a k)
  | none => divLimbs w one long a b

/-- **The quotient and the remainder are Lean's,** for any numbers, where `long` is right for divisors of three limbs or more. -/
theorem divMag_right {w : Nat} {one : List Nat → Nat → Nat} (ho : LeavesByOne w one) {long : List Nat → List Nat → List Nat × List Nat} {a b : List Nat}
    (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (nb : Normal b) (b0 : b ≠ [])
    (hl : 2 < b.length → 0 < digits a b → value (2 ^ w) (long a b).1 = value (2 ^ w) a / value (2 ^ w) b ∧ value (2 ^ w) (long a b).2 = value (2 ^ w) a % value (2 ^ w) b) :
    value (2 ^ w) (divMag w one long a b).1 = value (2 ^ w) a / value (2 ^ w) b
      ∧ value (2 ^ w) (divMag w one long a b).2 = value (2 ^ w) a % value (2 ^ w) b := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · -- (a limb below 1 is 0, and the highest one isn't)
      obtain ⟨low, top, rfl⟩ := (List.eq_nil_or_concat b).resolve_left b0
      rw [List.concat_eq_append] at hb nb
      have := (Limbs.cons.1 (Limbs.append.1 hb).2).1
      have z : top = 0 := by simpa using this
      subst z
      exact absurd (by simp) nb
    · exact h
  rw [divMag]
  split
  · rename_i k h
    exact ⟨shr_div hw ha h, by rw [(lowMag_right hw ha k).1, log2Exact_right h]⟩
  · exact divLimbs_right ho ha hb nb b0 hl

/-- And without zeros above them, where the number has none. -/
theorem divMag_normal {w : Nat} (one : List Nat → Nat → Nat) (long : List Nat → List Nat → List Nat × List Nat) {a : List Nat} (b : List Nat)
    (na : Normal a) : Normal (divMag w one long a b).1 ∧ Normal (divMag w one long a b).2 := by
  rw [divMag]
  split
  · exact ⟨norm_normal _, norm_normal _⟩
  · simp only [divLimbs]
    split
    · exact ⟨by simp [Normal], na⟩
    · split <;> exact ⟨norm_normal _, norm_normal _⟩

end BigNumbers

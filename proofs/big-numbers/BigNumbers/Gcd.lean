import BigNumbers.Shifts

/-!
# The greatest common divisor

`gcd_mag_into` takes the twos out of both numbers first, as GMP does, and gives the smaller power of two back at the end. Two words, or two pairs of them,
take differences and shifts, after a division where one word is much smaller than the other (how much is chosen by time alone: `gcdLimb_right` has it for
any), and a number and one limb what's left of the number by the limb's odd part, the remainder or the exact remainder
(`Rest`, which `restByLimb_right` in `Exact.lean` proves of them). What it asks for longer odd numbers, `gcd_by`, is taken here for their `Nat.gcd`,
and `Lehmer.lean` proves it (`gcdMag_lehmer`, with the half-gcds' rounds taken there).

| here | in the code | as read |
|---|---|---|
| `gcdByLimb`, `restByLimb` (`Exact.lean`) | `engines/slean-base/src/mag/gcd.rs` `gcd_by_limb` | `dd13751b` |
| `gcdWide2` | `engines/slean-base/src/mag/gcd.rs` `gcd_wide` | `6fb15d03` |
| `gcdWide2`, else `gcdMag` | `engines/slean-base/src/number.rs` `Natural::gcd` | `eabf381f` |
| `gcdMag` | `engines/slean-base/src/mag/gcd.rs` `gcd_mag_into` | `70fa05ae` |
| `twos` | `engines/slean-base/src/mag.rs` `twos` | `9d198636` |
| `gcdOdd` | `engines/slean-base/src/mag/gcd.rs` `gcd_odd` | `19181f7b` |
| `gcdWords`: of 64 bits | `engines/slean-base/src/mag/gcd.rs` `gcd_limb` | `ebf35d56` |
| `gcdWords`: of two small numbers | `engines/slean-rt/src/nat.rs` `gcd` | `0c214002` |
| `gcdWide2`, else `gcdMag` | `engines/slean-rt/src/nat.rs` `gcd_of_long` | `5205c23c` |
| `gcdTwoWords`, `gcdWide` | `engines/slean-base/src/mag/gcd.rs` `gcd_words` | `e342972e` |
-/

namespace BigNumbers

/-- `trailing_zeros` of a word that isn't 0. -/
def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => if x % 2 = 0 then trailing w (x / 2) + 1 else 0

theorem trailing_right {w x : Nat} (h : 0 < x) (lt : x < 2 ^ w) : ∃ y, x = 2 ^ trailing w x * y ∧ y % 2 = 1 := by
  induction w generalizing x with
  | zero => simp at lt; omega
  | succ w ih =>
    rw [trailing]
    split
    · obtain ⟨y, e, odd⟩ := ih (x := x / 2) (by omega) (by rw [Nat.pow_succ] at lt; omega)
      refine ⟨y, ?_, odd⟩
      rw [Nat.pow_succ]
      have : x = 2 * (x / 2) := by omega
      generalize trailing w (x / 2) = t at *
      rw [this, e]
      grind
    · exact ⟨x, by simp, by omega⟩

/-- `twos`: how often two divides a number, by its lowest limb that isn't 0. (There's one.) -/
def twos (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = 0 then w + twos w xs else trailing w x

/-- **A number is an odd one times as many twos.** -/
theorem twos_right {w : Nat} {xs : List Nat} (hx : Limbs (2 ^ w) xs) (h : 0 < value (2 ^ w) xs) :
    ∃ y, value (2 ^ w) xs = 2 ^ twos w xs * y ∧ y % 2 = 1 := by
  induction xs with
  | nil => simp [value] at h
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    rw [twos]
    by_cases z : x = 0
    · subst z
      simp only [ite_true, value, Nat.zero_add] at h ⊢
      obtain ⟨y, v, odd⟩ := ih lxs (Nat.pos_of_mul_pos_left h)
      exact ⟨y, by rw [v, Nat.pow_add, Nat.mul_assoc], odd⟩
    · simp only [z, ite_false, value]
      obtain ⟨y, e, odd⟩ := trailing_right (Nat.pos_of_ne_zero z) lx
      have le : trailing w x < w := by
        have pos : 0 < y := by omega
        have : 2 ^ trailing w x * 1 ≤ 2 ^ trailing w x * y := Nat.mul_le_mul_left _ pos
        exact (Nat.pow_lt_pow_iff_right (by decide)).1 (show 2 ^ trailing w x < 2 ^ w by omega)
      generalize trailing w x = t at *
      refine ⟨y + 2 ^ (w - t) * value (2 ^ w) xs, ?_, ?_⟩
      · have : 2 ^ w = 2 ^ t * 2 ^ (w - t) := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_add, ← Nat.mul_assoc, ← this, ← e]
      · have : 2 ^ (w - t) = 2 * 2 ^ (w - t - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [this, Nat.mul_assoc]
        omega

/-- **The twos of both numbers are those of their greatest common divisor.** -/
theorem gcd_twos {x y : Nat} (i j : Nat) (hx : x % 2 = 1) (hy : y % 2 = 1) : Nat.gcd (2 ^ i * x) (2 ^ j * y) = 2 ^ min i j * Nat.gcd x y := by
  have odd {x : Nat} (k : Nat) (hx : x % 2 = 1) : Nat.Coprime x (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hx]
    rfl
  rcases Nat.le_total i j with h | h
  · rw [Nat.min_eq_left h, show 2 ^ j = 2 ^ i * 2 ^ (j - i) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc, Nat.gcd_mul_left,
      (odd _ hx).symm.gcd_mul_left_cancel_right]
  · rw [Nat.min_eq_right h, show 2 ^ i = 2 ^ j * 2 ^ (i - j) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc, Nat.gcd_mul_left,
      (odd _ hy).symm.gcd_mul_left_cancel]

/-- What's left of a number without its twos has the same divisors in common with an odd one. -/
theorem gcd_odd_part {w d v : Nat} (h : 0 < d) (lt : d < 2 ^ w) (hv : v % 2 = 1) :
    Nat.gcd (d >>> trailing w d) v = Nat.gcd d v ∧ (d >>> trailing w d) % 2 = 1 ∧ d >>> trailing w d ≤ d ∧ d = 2 ^ trailing w d * (d >>> trailing w d) := by
  obtain ⟨y, e, odd⟩ := trailing_right h lt
  have s : d >>> trailing w d = y := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos _) e
  have g := gcd_twos (trailing w d) 0 odd hv
  rw [← e, Nat.min_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul] at g
  exact ⟨by rw [s, g], by rw [s]; exact odd, Nat.shiftRight_le _ _, by rw [s]; exact e⟩

theorem two_pow_dvd_odd {s z j : Nat} (hz : z % 2 = 1) : 2 ^ j ∣ 2 ^ s * z ↔ j ≤ s := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro lt
    have : 2 ^ (s + 1) ∣ 2 ^ s * z := Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) h
    rw [Nat.pow_succ] at this
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos s) this
    omega
  · intro le
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_mul_right _ _)

/-- The twos of a number are the powers of two that divide it. -/
theorem trailing_dvd {w x : Nat} (h : 0 < x) (lt : x < 2 ^ w) (j : Nat) : 2 ^ j ∣ x ↔ j ≤ trailing w x := by
  obtain ⟨y, e, odd⟩ := trailing_right h lt
  conv => lhs; rw [e]
  exact two_pow_dvd_odd odd

theorem trailing_eq {w w' x y : Nat} (hx : 0 < x) (hy : 0 < y) (lx : x < 2 ^ w) (ly : y < 2 ^ w') (h : ∀ j, 2 ^ j ∣ x ↔ 2 ^ j ∣ y) :
    trailing w x = trailing w' y := by
  have a := (trailing_dvd hx lx (trailing w x)).2 (Nat.le_refl _)
  have b := (trailing_dvd hy ly (trailing w' y)).2 (Nat.le_refl _)
  have a' := (trailing_dvd hy ly _).1 ((h _).1 a)
  have b' := (trailing_dvd hx lx _).1 ((h _).2 b)
  omega

theorem xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · intro h; subst h; exact Nat.xor_self a

theorem dvd_sub_xor {u v j : Nat} (le : v ≤ u) : 2 ^ j ∣ u - v ↔ 2 ^ j ∣ u ^^^ v := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.xor_mod_two_pow, xor_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, u - v = 2 ^ j * k := ⟨(u - v) / 2 ^ j, by have := Nat.div_add_mod (u - v) (2 ^ j); omega⟩
    have : u = v + 2 ^ j * k := by omega
    rw [this, Nat.add_mul_mod_self_left]
  · exact Nat.sub_mod_eq_zero_of_mod_eq

/-- **The twos of a difference are those of `u ^^^ v`.** -/
theorem trailing_xor {w u v : Nat} (ne : u ≠ v) (lu : u < 2 ^ w) (lv : v < 2 ^ w) :
    trailing w (u ^^^ v) = trailing w (if u < v then v - u else u - v) := by
  have lx : u ^^^ v < 2 ^ w := Nat.xor_lt_two_pow lu lv
  have px : 0 < u ^^^ v := Nat.pos_of_ne_zero (fun h => ne (xor_eq_zero_iff.1 h))
  split
  · apply trailing_eq px (by omega) lx (by omega)
    intro j; rw [Nat.xor_comm]; exact (dvd_sub_xor (by omega)).symm
  · apply trailing_eq px (by omega) lx (by omega)
    intro j; exact (dvd_sub_xor (by omega)).symm

/-- The twos of a number whose low word isn't 0 are those of its low word. -/
theorem trailing_low {w x : Nat} (h : x % 2 ^ 64 ≠ 0) (lt : x < 2 ^ w) : trailing w x = trailing 64 (x % 2 ^ 64) := by
  apply trailing_eq (by omega) (by omega) lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro j
  constructor
  · intro d
    by_cases le : j ≤ 64
    · rw [Nat.dvd_iff_mod_eq_zero] at d ⊢
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le), d]
    · exfalso
      have : 2 ^ 64 ∣ x := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) d
      exact h (Nat.dvd_iff_mod_eq_zero.1 this)
  · intro d
    by_cases le : j ≤ 64
    · rw [Nat.dvd_iff_mod_eq_zero] at d ⊢
      rw [← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 le), d]
    · exfalso
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) d
      have : 2 ^ 64 < 2 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
      have := Nat.mod_lt x (Nat.two_pow_pos 64)
      omega

/-- The twos of a number whose low word is 0: sixty-four, and those of the high word. -/
theorem trailing_high {w x : Nat} (h : x % 2 ^ 64 = 0) (pos : 0 < x) (lt : x < 2 ^ w) (lh : x >>> 64 < 2 ^ 64) :
    x >>> trailing w x = (x >>> 64) >>> trailing 64 (x >>> 64) := by
  have e : x = 2 ^ 64 * (x >>> 64) := by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_add_mod x (2 ^ 64); omega
  have ph : 0 < x >>> 64 := by
    apply Nat.pos_of_ne_zero; intro z; rw [z] at e; omega
  obtain ⟨y, ey, odd⟩ := trailing_right ph lh
  generalize trailing 64 (x >>> 64) = t at ey ⊢
  have whole : x = 2 ^ (64 + t) * y := by rw [Nat.pow_add, Nat.mul_assoc, ← ey]; exact e
  have t : trailing w x = 64 + t := by
    have a := (trailing_dvd pos lt (trailing w x)).2 (Nat.le_refl _)
    have a' : 2 ^ trailing w x ∣ 2 ^ (64 + t) * y := by rw [← whole]; exact a
    have b : 2 ^ (64 + t) ∣ x := by rw [whole]; exact Nat.dvd_mul_right _ _
    have := (trailing_dvd pos lt _).1 b
    have := (two_pow_dvd_odd odd).1 a'
    omega
  rw [t, Nat.shiftRight_add]

/-- What `v - u` modulo `2^w` is divided by, `u ^^^ v` is. -/
theorem dvd_wrapping {w j u v : Nat} (lu : u < 2 ^ w) (le : j ≤ w) : 2 ^ j ∣ v + 2 ^ w - u ↔ 2 ^ j ∣ u ^^^ v := by
  have p : 2 ^ j ∣ 2 ^ w := Nat.pow_dvd_pow 2 le
  by_cases h : u ≤ v
  · rw [show v + 2 ^ w - u = 2 ^ w + (v - u) by omega, Nat.dvd_add_right p, dvd_sub_xor h, Nat.xor_comm]
  · rw [show v + 2 ^ w - u = 2 ^ w - (u - v) by omega, ← dvd_sub_xor (show v ≤ u by omega)]
    constructor
    · intro d
      have := Nat.dvd_sub p d
      rwa [show 2 ^ w - (2 ^ w - (u - v)) = u - v by omega] at this
    · exact Nat.dvd_sub p

/-- The twos of `v - u` modulo `2^w`, what `wrapping_sub` gives, are those of `u ^^^ v`. -/
theorem trailing_wrapping {w u v : Nat} (ne : u ≠ v) (lu : u < 2 ^ w) (lv : v < 2 ^ w) :
    trailing w ((v + 2 ^ w - u) % 2 ^ w) = trailing w (u ^^^ v) := by
  have lx : u ^^^ v < 2 ^ w := Nat.xor_lt_two_pow lu lv
  have px : 0 < u ^^^ v := Nat.pos_of_ne_zero (fun h => ne (xor_eq_zero_iff.1 h))
  have lw := Nat.mod_lt (v + 2 ^ w - u) (Nat.two_pow_pos w)
  have pw : 0 < (v + 2 ^ w - u) % 2 ^ w := by
    by_cases h : u < v
    · rw [show v + 2 ^ w - u = v - u + 2 ^ w * 1 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  apply trailing_eq pw px lw lx
  intro j
  by_cases le : j ≤ w
  · rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 le), dvd_wrapping lu le]
  · have big : 2 ^ w < 2 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
    constructor
    · intro d; have := Nat.le_of_dvd pw d; omega
    · intro d; have := Nat.le_of_dvd px d; omega

/-- `gcd_odd`, on words of `w` bits: the smaller one of two odd numbers, and the odd part of their difference, whose twos are those of `v - u` modulo
`2^w`, which is there either way (`trailing_wrapping`): so they're found beside the difference, not after it. (`fuel` is more than there are steps.) -/
def gcdOdd (w : Nat) : (fuel : Nat) → (u v : Nat) → Nat
  | 0, u, _ => u
  | fuel + 1, u, v => if u = v then u else
    let d := if u < v then v - u else u - v
    gcdOdd w fuel (d >>> trailing w ((v + 2 ^ w - u) % 2 ^ w)) (if u < v then u else v)

theorem gcdOdd_right {w fuel u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (lu : u < 2 ^ w) (lv : v < 2 ^ w) (enough : u + v ≤ fuel) :
    gcdOdd w fuel u v = Nat.gcd u v := by
  induction fuel generalizing u v with
  | zero => omega
  | succ fuel ih =>
    rw [gcdOdd]
    split
    · rename_i e; rw [e, Nat.gcd_self]
    · rename_i ne
      rw [trailing_wrapping ne lu lv, trailing_xor ne lu lv]
      by_cases h : u < v
      · obtain ⟨g, odd, le, _⟩ := gcd_odd_part (w := w) (d := v - u) (by omega) (by omega) hu
        simp only [h, ite_true]
        rw [ih odd hu (by omega) lu (by omega), g, Nat.gcd_comm, Nat.gcd_sub_self_right (by omega)]
      · obtain ⟨g, odd, le, _⟩ := gcd_odd_part (w := w) (d := u - v) (by omega) (by omega) hv
        simp only [h, ite_false]
        rw [ih odd hv (by omega) lv (by omega), g, Nat.gcd_comm, Nat.gcd_sub_self_right (by omega), Nat.gcd_comm]

/-- `gcd_words`' loop on two words, while one of the two numbers has a high word: the odd part of the difference, by the twos of the low word of
`v - u` modulo `2^128`, or where that's 0, of the difference's high word; then `gcd_odd`. -/
def gcdWide : (fuel : Nat) → (u v : Nat) → Nat
  | 0, u, _ => u
  | fuel + 1, u, v =>
    if u < 2 ^ 64 ∧ v < 2 ^ 64 then gcdOdd 64 (u + v) u v else
    if u = v then u else
    let d := if u < v then v - u else u - v
    let low := (v + 2 ^ 128 - u) % 2 ^ 64
    let next := if low = 0 then (d >>> 64) >>> trailing 64 (d >>> 64) else d >>> trailing 64 low
    gcdWide fuel next (if u < v then u else v)

theorem gcdWide_right {fuel u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (lu : u < 2 ^ 128) (lv : v < 2 ^ 128) (enough : u + v ≤ fuel) :
    gcdWide fuel u v = Nat.gcd u v := by
  induction fuel generalizing u v with
  | zero => omega
  | succ fuel ih =>
    rw [gcdWide]
    split
    · rename_i small
      exact gcdOdd_right hu hv small.1 small.2 (Nat.le_refl _)
    · split
      · rename_i e; rw [e, Nat.gcd_self]
      · rename_i ne
        -- the low word of the difference modulo `2^128` is 0 where that of `u ^^^ v` is, and has its twos
        have l1 : (v + 2 ^ 128 - u) % 2 ^ 64 = 0 ↔ (u ^^^ v) % 2 ^ 64 = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, dvd_wrapping lu (by decide)]
        have l2 : (v + 2 ^ 128 - u) % 2 ^ 64 ≠ 0 → trailing 64 ((v + 2 ^ 128 - u) % 2 ^ 64) = trailing 64 ((u ^^^ v) % 2 ^ 64) := by
          intro z
          have p1 : 0 < (v + 2 ^ 128 - u) % 2 ^ 64 := Nat.pos_of_ne_zero z
          have p2 : 0 < (u ^^^ v) % 2 ^ 64 := Nat.pos_of_ne_zero (fun h => z (l1.2 h))
          have m1 := Nat.mod_lt (v + 2 ^ 128 - u) (Nat.two_pow_pos 64)
          have m2 := Nat.mod_lt (u ^^^ v) (Nat.two_pow_pos 64)
          apply trailing_eq p1 p2 m1 m2
          intro j
          by_cases le : j ≤ 64
          · rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 le), Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 le), dvd_wrapping lu (by omega)]
          · have big : 2 ^ 64 < 2 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
            constructor
            · intro d; have := Nat.le_of_dvd p1 d; omega
            · intro d; have := Nat.le_of_dvd p2 d; omega
        -- the odd part of the difference, either way
        have odd_part : ∀ d, 0 < d → d < 2 ^ 128 →
            ((v + 2 ^ 128 - u) % 2 ^ 64 = 0 → d % 2 ^ 64 = 0) → d = (if u < v then v - u else u - v) →
            (if (v + 2 ^ 128 - u) % 2 ^ 64 = 0 then (d >>> 64) >>> trailing 64 (d >>> 64) else d >>> trailing 64 ((v + 2 ^ 128 - u) % 2 ^ 64))
              = d >>> trailing 128 d := by
          intro d pd ld low _
          have lh : d >>> 64 < 2 ^ 64 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact ld
          split
          · rename_i z; exact (trailing_high (low z) pd ld lh).symm
          · rename_i z
            have lx : u ^^^ v < 2 ^ 128 := Nat.xor_lt_two_pow lu lv
            rename_i e
            rw [l2 z, e, ← trailing_xor ne lu lv, trailing_low (fun h => z (l1.2 h)) lx]
        have dd : ∀ d, d = (if u < v then v - u else u - v) → (v + 2 ^ 128 - u) % 2 ^ 64 = 0 → d % 2 ^ 64 = 0 := by
          intro d e z
          have z := l1.1 z
          rw [Nat.xor_mod_two_pow, xor_eq_zero_iff] at z
          rw [e]
          split
          · exact Nat.sub_mod_eq_zero_of_mod_eq z.symm
          · exact Nat.sub_mod_eq_zero_of_mod_eq z
        by_cases h : u < v
        · obtain ⟨g, odd, le, _⟩ := gcd_odd_part (w := 128) (d := v - u) (by omega) (by omega) hu
          simp only [h, ite_true] at odd_part dd ⊢
          rw [odd_part (v - u) (by omega) (by omega) (dd _ rfl) rfl]
          rw [ih odd hu (by omega) lu (by omega), g, Nat.gcd_comm, Nat.gcd_sub_self_right (by omega)]
        · obtain ⟨g, odd, le, _⟩ := gcd_odd_part (w := 128) (d := u - v) (by omega) (by omega) hv
          simp only [h, ite_false] at odd_part dd ⊢
          rw [odd_part (u - v) (by omega) (by omega) (dd _ rfl) rfl]
          rw [ih odd hv (by omega) lv (by omega), g, Nat.gcd_comm, Nat.gcd_sub_self_right (by omega), Nat.gcd_comm]

/-- `gcd_words`: `u | v` has the twos of both. -/
def gcdTwoWords (u v : Nat) : Nat :=
  if u = 0 ∨ v = 0 then u ||| v else
  gcdWide (u + v) (u >>> trailing 128 u) (v >>> trailing 128 v) <<< min (trailing 128 u) (trailing 128 v)

/-- **`gcd_words` is `Nat.gcd`.** -/
theorem gcdTwoWords_right {u v : Nat} (lu : u < 2 ^ 128) (lv : v < 2 ^ 128) : gcdTwoWords u v = Nat.gcd u v := by
  rw [gcdTwoWords]
  split
  · rename_i h
    rcases h with h | h <;> simp [h]
  · obtain ⟨_, ox, lx, sx⟩ := gcd_odd_part (w := 128) (d := u) (v := 1) (by omega) lu (by decide)
    obtain ⟨_, oy, ly, sy⟩ := gcd_odd_part (w := 128) (d := v) (v := 1) (by omega) lv (by decide)
    rw [gcdWide_right ox oy (by omega) (by omega) (by omega), Nat.shiftLeft_eq, Nat.mul_comm, ← gcd_twos _ _ ox oy, ← sx, ← sy]

/-- `gcd_limb` once the numbers are in order, for words of `w` bits: divisions for as long as `v` is `2^much` times smaller than `u` or more, then differences
and shifts; `u | v` has the twos of both. -/
def gcdLimb (w much u v : Nat) : Nat :=
  if v ≤ u >>> much then
    if _h : v = 0 then u else gcdLimb w much v (u % v)
  else gcdOdd w (u + v) (u >>> trailing w u) (v >>> trailing w v) <<< min (trailing w u) (trailing w v)
termination_by v
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))

/-- **It's `Nat.gcd`, whenever it divides.** -/
theorem gcdLimb_right {w much u v : Nat} (le : v ≤ u) (lu : u < 2 ^ w) : gcdLimb w much u v = Nat.gcd u v := by
  induction v using Nat.strongRecOn generalizing u with
  | ind v ih =>
  have lv : v < 2 ^ w := by omega
  rw [gcdLimb]
  split
  · split
    · rename_i h; subst h; simp
    · rename_i h
      have less := Nat.mod_lt u (Nat.pos_of_ne_zero h)
      rw [ih _ less (Nat.le_of_lt less) lv, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  · rename_i more
    have v0 : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le more)
    clear more
    obtain ⟨x, ex, hx⟩ := trailing_right (w := w) (x := u) (by omega) lu
    obtain ⟨y, ey, hy⟩ := trailing_right (w := w) (x := v) (by omega) lv
    obtain ⟨_, ox, lx, sx⟩ := gcd_odd_part (w := w) (d := u) (v := 1) (by omega) lu (by decide)
    obtain ⟨_, oy, ly, sy⟩ := gcd_odd_part (w := w) (d := v) (v := 1) (by omega) lv (by decide)
    rw [gcdOdd_right ox oy (by omega) (by omega) (by omega), Nat.shiftLeft_eq, Nat.mul_comm, ← gcd_twos _ _ ox oy, ← sx, ← sy]

/-- `gcd_limb`: the larger number first. (`MUCH` is 2; any other would do.) -/
def gcdWords (w u v : Nat) : Nat := if u < v then gcdLimb w 2 v u else gcdLimb w 2 u v

/-- **`gcd_limb` is `Nat.gcd`.** -/
theorem gcdWords_right {w u v : Nat} (lu : u < 2 ^ w) (lv : v < 2 ^ w) : gcdWords w u v = Nat.gcd u v := by
  rw [gcdWords]
  split
  · rw [gcdLimb_right (by omega) lv, Nat.gcd_comm]
  · exact gcdLimb_right (by omega) lu

/-- A power of two has no divisor but 1 in common with an odd number. -/
theorem coprime_two_pow {x : Nat} (k : Nat) (hx : x % 2 = 1) : Nat.Coprime x (2 ^ k) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hx]
  rfl

/-- The twos of `x ||| y` are the fewer of theirs. -/
theorem trailing_or {w x y : Nat} (hx : 0 < x) (hy : 0 < y) (lx : x < 2 ^ w) (ly : y < 2 ^ w) :
    trailing w (x ||| y) = min (trailing w x) (trailing w y) := by
  have lz : x ||| y < 2 ^ w := Nat.or_lt_two_pow lx ly
  have pz : 0 < x ||| y := by
    apply Nat.pos_of_ne_zero; intro h; rw [Nat.or_eq_zero_iff] at h; omega
  have both (j : Nat) : j ≤ trailing w (x ||| y) ↔ j ≤ trailing w x ∧ j ≤ trailing w y := by
    rw [← trailing_dvd pz lz j, ← trailing_dvd hx lx j, ← trailing_dvd hy ly j, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_iff_mod_eq_zero, Nat.or_mod_two_pow, Nat.or_eq_zero_iff]
  have := (both _).1 (Nat.le_refl _)
  have := (both (min (trailing w x) (trailing w y))).2 ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  omega

/-- What `rest` gives of a number by an odd one of a limb: one below it, with the same divisors in common with it, as the remainder and the exact
remainder do (`restByLimb_right` in `Exact.lean`). -/
def Rest (rest : List Nat → Nat → Nat) : Prop :=
  ∀ a d, Limbs (2 ^ 64) a → d % 2 = 1 → d < 2 ^ 64 → rest a d < d ∧ Nat.gcd d (rest a d) = Nat.gcd d (value (2 ^ 64) a)

/-- `gcd_by_limb`: of the odd part of `d` and what `rest` leaves of the number by it, in a word, with the twos that both have, those of `d` or of the
number's lowest limb. -/
def gcdByLimb (rest : List Nat → Nat → Nat) (a : List Nat) (d : Nat) : Nat :=
  let odd := d >>> trailing 64 d
  (gcdWords 64 odd (rest a odd) <<< trailing 64 (d ||| a.headD 0)) % 2 ^ 64

/-- **`gcd_by_limb` is `Nat.gcd`.** -/
theorem gcdByLimb_right {rest : List Nat → Nat → Nat} (hr : Rest rest) {a : List Nat} {d : Nat} (ha : Limbs (2 ^ 64) a) (na : Normal a)
    (a0 : a ≠ []) (hd : 0 < d) (ld : d < 2 ^ 64) : gcdByLimb rest a d = Nat.gcd (value (2 ^ 64) a) d := by
  obtain ⟨_, odd, le, ed⟩ := gcd_odd_part (w := 64) (v := 1) hd ld (by decide)
  have lo : d >>> trailing 64 d < 2 ^ 64 := by omega
  obtain ⟨r1, r2⟩ := hr a _ ha odd lo
  have pa : 0 < value (2 ^ 64) a := by
    have := na.le_value (β := 2 ^ 64) a0
    have : 0 < (2 ^ 64) ^ (a.length - 1) := Nat.pow_pos (Nat.two_pow_pos _)
    omega
  obtain ⟨y, ey, hy⟩ := twos_right ha pa
  have small : trailing 64 d < 64 := by
    have : 2 ^ trailing 64 d * 1 ≤ 2 ^ trailing 64 d * (d >>> trailing 64 d) := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (show 2 ^ trailing 64 d < 2 ^ 64 by omega)
  have t : trailing 64 (d ||| a.headD 0) = min (twos 64 a) (trailing 64 d) := by
    match a, ha, a0 with
    | [], _, a0 => exact absurd rfl a0
    | x :: xs, ha, _ =>
      simp only [List.headD_cons, twos]
      by_cases z : x = 0
      · subst z
        simp only [Nat.or_zero, ite_true]
        omega
      · simp only [z, ite_false]
        rw [trailing_or hd (Nat.pos_of_ne_zero z) ld (Limbs.cons.1 ha).1, Nat.min_comm]
  have g : Nat.gcd (value (2 ^ 64) a) d = 2 ^ min (twos 64 a) (trailing 64 d) * Nat.gcd y (d >>> trailing 64 d) := by
    conv => lhs; rw [ey, ed]
    exact gcd_twos _ _ hy odd
  have e2 : Nat.gcd (d >>> trailing 64 d) (value (2 ^ 64) a) * 2 ^ min (twos 64 a) (trailing 64 d) = Nat.gcd (value (2 ^ 64) a) d := by
    rw [g, ey, (coprime_two_pow (twos 64 a) odd).symm.gcd_mul_left_cancel_right, Nat.gcd_comm, Nat.mul_comm]
  simp only [gcdByLimb]
  rw [gcdWords_right lo (by omega), r2, Nat.shiftLeft_eq, t, e2, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.gcd_le_right _ hd) ld)]

/-- `gcd_wide`: where one of the numbers has a limb, or both two at most, in a word or two. -/
def gcdWide2 (rest : List Nat → Nat → Nat) (a b : List Nat) : Option Nat :=
  let (a, b) := if b.length ≤ a.length then (a, b) else (b, a)
  match a, b with
  | _, [] => if a.length ≤ 2 then some (value (2 ^ 64) a) else none
  | [p], [d] => some (gcdWords 64 p d)
  | _, [d] => some (gcdByLimb rest a d)
  | [_, _], [_, _] => some (gcdTwoWords (value (2 ^ 64) a) (value (2 ^ 64) b))
  | _, _ => none

/-- `gcd_mag_into`. `gcd` is what `gcd_by` gives for two numbers that aren't 0. -/
def gcdMag (rest : List Nat → Nat → Nat) (gcd : Nat → Nat → Nat) (a b : List Nat) : Nat :=
  let (a, b) := if b.length ≤ a.length then (a, b) else (b, a)
  if b = [] ∨ a = b then value (2 ^ 64) a else
  match gcdWide2 rest a b with
  | some g => g
  | none =>
  match b with
  | [] => value (2 ^ 64) a
  | _ =>
    let (i, j) := (twos 64 a, twos 64 b)
    gcd (value (2 ^ 64) (shrMag 64 a i)) (value (2 ^ 64) (shrMag 64 b j)) <<< min i j

theorem value_lt_pow {a : List Nat} (ha : Limbs (2 ^ 64) a) {n : Nat} (h : a.length ≤ n) : value (2 ^ 64) a < 2 ^ (64 * n) := by
  have := value_lt ha
  have : (2 ^ 64) ^ a.length ≤ (2 ^ 64) ^ n := Nat.pow_le_pow_right (by decide) h
  rw [← Nat.pow_mul] at this
  rw [← Nat.pow_mul] at *
  omega

/-- **`gcd_wide` is `Nat.gcd`** where it has an answer. -/
theorem gcdWide2_right {rest : List Nat → Nat → Nat} (hr : Rest rest) {a b : List Nat} {g : Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (nb : Normal b) (na : Normal a) (h : gcdWide2 rest a b = some g) : g = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
  have pos {a : List Nat} (na : Normal a) (h : a ≠ []) : 0 < value (2 ^ 64) a := by
    have := na.le_value (β := 2 ^ 64) h
    have : 0 < (2 ^ 64) ^ (a.length - 1) := Nat.pow_pos (Nat.two_pow_pos _)
    omega
  have one {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (na : Normal a) (nb : Normal b) {g : Nat}
      (e : gcdWide2 rest a b = some g) : g = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
    simp only [gcdWide2, h, ite_true] at e
    split at e
    · split at e
      · cases e; simp [value]
      · cases e
    · rename_i p d
      cases e
      have lp := (Limbs.cons.1 ha).1
      have ld := (Limbs.cons.1 hb).1
      simp only [value, Nat.mul_zero, Nat.add_zero]
      exact gcdWords_right lp ld
    · rename_i d _
      cases e
      have ld := (Limbs.cons.1 hb).1
      have hd : 0 < d := by have := pos nb (by simp); simpa [value] using this
      rw [gcdByLimb_right hr ha na (by intro z; subst z; simp at h) hd ld]
      simp [value]
    · cases e
      exact gcdTwoWords_right (value_lt_pow (n := 2) ha (by simp)) (value_lt_pow (n := 2) hb (by simp))
    · cases e
  by_cases l : b.length ≤ a.length
  · exact one l ha hb na nb h
  · have e : gcdWide2 rest a b = gcdWide2 rest b a := by
      simp only [gcdWide2, l, ite_false, show a.length ≤ b.length by omega, ite_true]
    rw [e] at h
    rw [one (by omega) hb ha nb na h, Nat.gcd_comm]

/-- **`gcd_mag_into` is `Nat.gcd`.** -/
theorem gcdMag_right {rest : List Nat → Nat → Nat} (hr : Rest rest) {gcd : Nat → Nat → Nat} (hg : ∀ x y, 0 < x → 0 < y → gcd x y = Nat.gcd x y)
    {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (na : Normal a) (nb : Normal b) :
    gcdMag rest gcd a b = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
  have hw : 0 < 64 := by decide
  have pos {a : List Nat} (na : Normal a) (h : a ≠ []) : 0 < value (2 ^ 64) a := by
    have := na.le_value (β := 2 ^ 64) h
    have : 0 < (2 ^ 64) ^ (a.length - 1) := Nat.pow_pos (Nat.two_pow_pos _)
    omega
  have one {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (na : Normal a) (nb : Normal b) :
      (if b = [] ∨ a = b then value (2 ^ 64) a else
       match gcdWide2 rest a b with
       | some g => g
       | none =>
       match b with
       | [] => value (2 ^ 64) a
       | _ =>
         let (i, j) := (twos 64 a, twos 64 b)
         gcd (value (2 ^ 64) (shrMag 64 a i)) (value (2 ^ 64) (shrMag 64 b j)) <<< min i j) = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
    split
    · rename_i e
      rcases e with e | e
      · subst e; simp [value]
      · subst e; rw [Nat.gcd_self]
    split
    · rename_i g e
      exact gcdWide2_right hr ha hb nb na e
    match b, hb, nb, h with
    | [], _, _, _ => simp [value]
    | x :: b, hb, nb, h =>
      have ea : a ≠ [] := by intro e; subst e; simp at h
      obtain ⟨p, ep, hp⟩ := twos_right ha (pos na ea)
      obtain ⟨q, eq, hq⟩ := twos_right hb (pos nb (by simp))
      show gcd (value (2 ^ 64) (shrMag 64 a (twos 64 a))) (value (2 ^ 64) (shrMag 64 (x :: b) (twos 64 (x :: b)))) <<<
        min (twos 64 a) (twos 64 (x :: b)) = _
      generalize x :: b = b at *
      rw [(shrMag_right hw ha _).1, (shrMag_right hw hb _).1]
      generalize twos 64 a = i at *
      generalize twos 64 b = j at *
      rw [ep, eq, gcd_twos i j hp hq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), hg _ _ (by omega) (by omega), Nat.mul_comm]
  rw [gcdMag]
  by_cases h : b.length ≤ a.length
  · simp only [h, ite_true]
    exact one h ha hb na nb
  · simp only [h, ite_false]
    rw [one (by omega) hb ha nb na, Nat.gcd_comm]

end BigNumbers

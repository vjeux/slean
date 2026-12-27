import BigNumbers.Bits

/-!
# `BitVec`'s functions

Lean defines them by `Nat`'s, most of them with `2 ^ w` as a number, some bit by bit. The runtime has a function for each that goes over the limbs once.
`X_right` says that where the runtime's `x` has an answer, it's the number that Lean's own `BitVec.X` gives, for every width and all arguments. It has
none for a width past `2^32 - 1`, for which Lean's own code ends the process. (That it has none either for a number of more than `w` bits, which `sorry`, an
axiom or `unsafe` code can make a `BitVec w` of, is left out: `vector`, `has_bits`. Lean's own code runs then, and `signed_cmp`, `msb` and `hash` do what it
does: `any_bits_are_as_in_stock_lean`, slean-init.)

| here | in the code | as read |
|---|---|---|
| `width` | `engines/slean-rt/src/bits.rs` `width` | `d80958d7` |
| `x < 2 ^ w` | `engines/slean-rt/src/bits.rs` `has_bits` | `11890feb` |
| `limbs` | `engines/slean-rt/src/bits.rs` `vector` | `cd5fe289` |
| `word` | `engines/slean-rt/src/bits.rs` `word` | `4be3bc3a` |
| `lowWord` | `engines/slean-rt/src/bits.rs` `low_word` | `2a149c82` |
| `ofNat` | `engines/slean-rt/src/bits.rs` `of_nat` | `e4c04e14` |
| `add` | `engines/slean-rt/src/bits.rs` `add` | `c04e2945` |
| `sub` | `engines/slean-rt/src/bits.rs` `sub` | `466c4731` |
| `mul` | `engines/slean-rt/src/bits.rs` `mul` | `6bb7899d` |
| `neg` | `engines/slean-rt/src/bits.rs` `neg` | `0d3e1070` |
| `not` | `engines/slean-rt/src/bits.rs` `not` | `810e162b` |
| `not` of 0 | `engines/slean-rt/src/bits.rs` `all_ones` | `d8bf4e63` |
| `msb` | `engines/slean-rt/src/bits.rs` `msb` | `2e5990b0` |
| `toInt` | `engines/slean-rt/src/bits.rs` `to_int` | `6c03e7bd` |
| `ofInt` | `engines/slean-rt/src/bits.rs` `of_int` | `cf6d382a` |
| `signedCmp` | `engines/slean-rt/src/bits.rs` `signed_cmp` | `50342941` |
| `asInt` | `engines/slean-rt/src/bits.rs` `as_int` | `f7e96cec` |
| `slt` | `engines/slean-rt/src/bits.rs` `slt` | `e9f39263` |
| `sle` | `engines/slean-rt/src/bits.rs` `sle` | `57ea2fba` |
| `shiftLeft` | `engines/slean-rt/src/bits.rs` `shift_left` | `cd050f9d` |
| `sshiftRight` | `engines/slean-rt/src/bits.rs` `sshift_right` | `89a0bd92` |
| `extractLsb` | `engines/slean-rt/src/bits.rs` `extract` | `122c5b56` |
| `appendTo` | `engines/slean-rt/src/bits.rs` `append` | `7dfe6378` |
| `signExtend` | `engines/slean-rt/src/bits.rs` `sign_extend` | `d5f7b5c3` |
| `rotate` | `engines/slean-base/src/mag/bits.rs` `rotate_into` | `0cdd6604` |
| `rotate` | `engines/slean-rt/src/bits.rs` `rotate` | `ef65335b` |
| `n % w` | `engines/slean-rt/src/bits.rs` `remainder` | `8d0adef9` |
| `rotateLeft` | `engines/slean-rt/src/bits.rs` `rotate_left` | `96586792` |
| `rotateRight` | `engines/slean-rt/src/bits.rs` `rotate_right` | `bcefb878` |
| `reversed` | `engines/slean-rt/src/bits.rs` `reverse` | `0ebe7f3e` |
| `clz` | `engines/slean-rt/src/bits.rs` `clz` | `fad25db4` |
| `ctz` | `engines/slean-rt/src/bits.rs` `ctz` | `f1fba55f` |
| `cpop` | `engines/slean-rt/src/bits.rs` `cpop` | `e88510e8` |
| `hash` | `engines/slean-base/src/mag/bits.rs` `hash_bits` | `e89cce4d` |
| `hash` | `engines/slean-rt/src/bits.rs` `hash` | `cdeaabd4` |
| `adc` | `engines/slean-rt/src/bits.rs` `adc` | `635760ec` |
-/

namespace BigNumbers

/-- `width`. -/
def width (w : Nat) : Option Nat := if w < 2 ^ 32 then some w else none

/-- A number's limbs, as its object has them. -/
abbrev limbs (n : Nat) : List Nat := limbsOf (2 ^ 64) n

theorem limbs_right (n : Nat) : value (2 ^ 64) (limbs n) = n ∧ Held (2 ^ 64) (limbs n) := limbsOf_right (by decide) n

/-- `word`: the lowest limb. -/
def word (xs : List Nat) : Nat := xs.headD 0

/-- `low_word`: `n & (u64::MAX >> (64 - w))` is `n % 2 ^ w`. -/
def lowWord (n w : Nat) : Nat := n % 2 ^ w

theorem word_limbs (n : Nat) : word (limbs n) = n % 2 ^ 64 := by
  obtain ⟨v, l, _⟩ := limbs_right n
  cases h : limbs n with
  | nil => rw [h] at v; simp only [value] at v; subst v; rfl
  | cons x xs =>
    rw [h] at v l
    rw [value] at v
    show x = n % 2 ^ 64
    rw [← v, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Limbs.cons.1 l).1]

theorem word_vector {w n : Nat} (h : w ≤ 64) (lt : n < 2 ^ w) : word (limbs n) = n := by
  rw [word_limbs]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) h))

/-- What's computed in a word is right below the bit `w`. -/
theorem lowWord_mod {w : Nat} (h : w ≤ 64) (n : Nat) : lowWord (n % 2 ^ 64) w = n % 2 ^ w :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

/-- The bits of a number, 0 for 0. -/
def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem lt_bits (n : Nat) : n < 2 ^ bits n := by
  rw [bits]
  split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem bits_le {n w : Nat} : bits n ≤ w ↔ n < 2 ^ w := by
  constructor
  · intro h; exact Nat.lt_of_lt_of_le (lt_bits n) (Nat.pow_le_pow_right (by decide) h)
  · intro h
    rw [bits]
    split
    · omega
    · rename_i z; exact (Nat.log2_lt z).2 h

/-- `of_nat`. -/
def ofNat (w n : Nat) : Option Nat := do
  let w ← width w
  if bits n ≤ w then return n
  if w ≤ 64 then return lowWord (word (limbs n)) w
  return value (2 ^ 64) (lowMag 64 (limbs n) w)

/-- **`BitVec.ofNat`.** -/
theorem of_nat_right {w n r : Nat} (h : ofNat w n = some r) : (BitVec.ofNat w n).toNat = r := by
  simp only [ofNat, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    rw [BitVec.toNat_ofNat]
    split at h
    · cases h
      exact Nat.mod_eq_of_lt (bits_le.1 ‹_›)
    · split at h
      · cases h
        rw [word_limbs, lowWord_mod ‹_›]
      · cases h
        obtain ⟨v, l, _⟩ := limbs_right n
        rw [(lowMag_right (by decide) l w).1, v]
  · simp at h

/-- `add`. -/
def add (w x y : Nat) : Option Nat := do
  let w ← width w
  if w ≤ 64 then return lowWord ((word (limbs x) + word (limbs y)) % 2 ^ 64) w
  return value (2 ^ 64) (keepLow 64 (addMag (2 ^ 64) (limbs x) (limbs y)) w)

/-- **`BitVec.add`.** -/
theorem add_right {w : Nat} (x y : BitVec w) {r : Nat} (h : add w x.toNat y.toNat = some r) : (BitVec.add x y).toNat = r := by
  show (x + y).toNat = r
  rw [BitVec.toNat_add]
  simp only [add, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · cases h
      rw [word_vector ‹_› x.isLt, word_vector ‹_› y.isLt, lowWord_mod ‹_›]
    · cases h
      obtain ⟨v, l, _⟩ := limbs_right x.toNat
      obtain ⟨v', l', _⟩ := limbs_right y.toNat
      obtain ⟨s, ls⟩ := addMag_right (by decide) l l'
      rw [(keepLow_right (by decide) ls w).1, s, v, v']
  · simp at h

/-- `mul`. -/
def mul (w x y : Nat) : Option Nat := do
  let w ← width w
  if w ≤ 64 then return lowWord (word (limbs x) * word (limbs y) % 2 ^ 64) w
  return (x * y) % 2 ^ w

/-- **`BitVec.mul`,** `mul_mag_into` taken for the product and `keep_low` for the remainder. -/
theorem mul_right {w : Nat} (x y : BitVec w) {r : Nat} (h : mul w x.toNat y.toNat = some r) : (BitVec.mul x y).toNat = r := by
  show (x * y).toNat = r
  rw [BitVec.toNat_mul]
  simp only [mul, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · cases h
      rw [word_vector ‹_› x.isLt, word_vector ‹_› y.isLt, lowWord_mod ‹_›]
    · cases h
      rfl
  · simp at h

/-- A difference in a word, and in `w` bits. -/
theorem word_sub {w x y : Nat} (h : w ≤ 64) (ly : y ≤ 2 ^ w) : (2 ^ 64 + x - y) % 2 ^ w = (2 ^ w - y + x) % 2 ^ w := by
  have e : 2 ^ 64 = 2 ^ w * (2 ^ (64 - w) - 1) + 2 ^ w := by
    have : 0 < 2 ^ (64 - w) := Nat.two_pow_pos _
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel this, ← Nat.pow_add]
    congr 1
    omega
  rw [show 2 ^ 64 + x - y = 2 ^ w * (2 ^ (64 - w) - 1) + (2 ^ w - y + x) by omega, Nat.mul_add_mod]

/-- `sub`. -/
def sub (w x y : Nat) : Option Nat := do
  let w ← width w
  if w ≤ 64 then return lowWord ((2 ^ 64 + word (limbs x) - word (limbs y)) % 2 ^ 64) w
  return value (2 ^ 64) (subLow 64 (limbs x) (limbs y) w)

/-- **`BitVec.sub`.** -/
theorem sub_right {w : Nat} (x y : BitVec w) {r : Nat} (h : sub w x.toNat y.toNat = some r) : (BitVec.sub x y).toNat = r := by
  show (x - y).toNat = r
  rw [BitVec.toNat_sub]
  simp only [sub, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · cases h
      rw [word_vector ‹_› x.isLt, word_vector ‹_› y.isLt, lowWord_mod ‹_›, word_sub ‹_› (Nat.le_of_lt y.isLt)]
    · cases h
      obtain ⟨v, hx⟩ := limbs_right x.toNat
      obtain ⟨v', hy⟩ := limbs_right y.toNat
      rw [subLow_right (by decide) hx hy (by rw [v]; exact x.isLt) (by rw [v']; exact y.isLt), v, v']
  · simp at h

/-- A number's limbs at the bottom of a room of `n` limbs. -/
def inRoom (n : Nat) (xs : List Nat) : List Nat := xs ++ List.replicate (n - xs.length) 0

theorem inRoom_right {n : Nat} {xs : List Nat} (h : Limbs (2 ^ 64) xs) :
    value (2 ^ 64) (inRoom n xs) = value (2 ^ 64) xs ∧ Limbs (2 ^ 64) (inRoom n xs) ∧ n ≤ (inRoom n xs).length :=
  ⟨by rw [inRoom, value_append, value_zeros, Nat.mul_zero, Nat.add_zero], Limbs.append.2 ⟨h, Limbs.zeros (by decide) _⟩, by simp [inRoom]; omega⟩

/-- `neg`. -/
def neg (w x : Nat) : Option Nat := do
  let w ← width w
  if w ≤ 64 then return lowWord ((2 ^ 64 - word (limbs x)) % 2 ^ 64) w
  return value (2 ^ 64) (negLow 64 (inRoom (limbsFor 64 w) (limbs x)) w)

/-- **`BitVec.neg`.** -/
theorem neg_right {w : Nat} (x : BitVec w) {r : Nat} (h : neg w x.toNat = some r) : (BitVec.neg x).toNat = r := by
  show (-x).toNat = r
  rw [BitVec.toNat_neg]
  simp only [neg, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · cases h
      have := word_sub (x := 0) ‹_› (Nat.le_of_lt x.isLt)
      rw [word_vector ‹_› x.isLt, lowWord_mod ‹_›]
      simpa using this.symm
    · cases h
      obtain ⟨v, l, _⟩ := limbs_right x.toNat
      obtain ⟨v', l', n⟩ := inRoom_right (n := limbsFor 64 w) l
      have := le_limbsFor (w := 64) (by decide) w
      rw [(negLow_right (by decide) l' n (by omega)).1, v', v, Nat.mod_eq_of_lt x.isLt]
  · simp at h

/-- `not`. -/
def not (w x : Nat) : Option Nat := do
  let w ← width w
  if w ≤ 64 then return lowWord (2 ^ 64 - 1 - word (limbs x)) w
  return value (2 ^ 64) (notLow 64 (inRoom (limbsFor 64 w) (limbs x)) w)

theorem not_value {w x r : Nat} (lt : x < 2 ^ w) (h : not w x = some r) : r = 2 ^ w - 1 - x := by
  simp only [not, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · rename_i s
      cases h
      have big : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) s
      have e : 2 ^ 64 = 2 ^ w * 2 ^ (64 - w) := by rw [← Nat.pow_add]; congr 1; omega
      rw [word_vector s lt, lowWord, other_mod (t := x) (Nat.two_pow_pos w) (q := 2 ^ (64 - w)) (by rw [← e]; omega), Nat.mod_eq_of_lt lt]
    · cases h
      obtain ⟨v, l, _⟩ := limbs_right x
      obtain ⟨v', l', n⟩ := inRoom_right (n := limbsFor 64 w) l
      rw [(notLow_right (by decide) l' n).1, v', v, Nat.mod_eq_of_lt lt]
  · simp at h

/-- **`BitVec.not`.** -/
theorem not_right {w : Nat} (x : BitVec w) {r : Nat} (h : not w x.toNat = some r) : (BitVec.not x).toNat = r := by
  show (~~~x).toNat = r
  rw [BitVec.toNat_not, not_value x.isLt h]

/-- **`BitVec.allOnes`.** -/
theorem all_ones_right {w r : Nat} (h : not w 0 = some r) : (BitVec.allOnes w).toNat = r := by
  rw [BitVec.toNat_allOnes, not_value (Nat.two_pow_pos w) h, Nat.sub_zero]

/-! ## The sign -/

/-- `msb`. -/
def msb (w x : Nat) : Bool := w != 0 && bit 64 (limbs x) (w - 1)

/-- **`BitVec.msb`.** -/
theorem msb_right {w : Nat} (x : BitVec w) : msb w x.toNat = BitVec.msb x := by
  obtain ⟨v, l, _⟩ := limbs_right x.toNat
  rw [msb, bit_right (by decide) l, v, BitVec.msb_eq_getLsbD_last, BitVec.testBit_toNat]
  by_cases z : w = 0
  · subst z
    simp [BitVec.eq_nil x]
  · simp [z]

/-- A number with the highest one of `w` bits has as many. -/
theorem msb_bits {w x : Nat} (lt : x < 2 ^ w) (h : msb w x = true) : bits x = w ∧ w ≠ 0 := by
  obtain ⟨v, l, _⟩ := limbs_right x
  rw [msb, bit_right (by decide) l, v] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have le := bits_le.2 lt
  have : ¬ bits x ≤ w - 1 := fun c => by
    rw [Nat.testBit_lt_two_pow (bits_le.1 c)] at h
    cases h.2
  omega

/-- `to_int`: below zero `x` fills its room, so that's as long as `w` bits are. -/
def toInt? (w x : Nat) : Option Int := do
  let below := msb w x
  let w ← width w
  return if below then -(value (2 ^ 64) (negLow 64 (limbs x) w) : Int) else x

theorem limbs_reach {w x : Nat} (lt : x < 2 ^ w) (h : msb w x = true) : limbsFor 64 w ≤ (limbs x).length ∧ 0 < (limbs x).length := by
  obtain ⟨v, l, _⟩ := limbs_right x
  have h := msb_bits lt h
  have lt := value_lt l
  rw [v, ← Nat.pow_mul] at lt
  have := bits_le.2 lt
  rw [limbsFor]
  omega

/-- **`BitVec.toInt`.** -/
theorem to_int_right {w : Nat} (x : BitVec w) {r : Int} (h : toInt? w x.toNat = some r) : BitVec.toInt x = r := by
  rw [BitVec.toInt_eq_msb_cond, ← msb_right]
  simp only [toInt?, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    split
    · rename_i b
      obtain ⟨v, l, _⟩ := limbs_right x.toNat
      obtain ⟨n, some⟩ := limbs_reach x.isLt b
      have := x.isLt
      rw [(negLow_right (by decide) l n some).1, v, Nat.mod_eq_of_lt this]
      have pos : 0 < x.toNat := by
        apply Nat.pos_of_ne_zero
        intro z
        have := msb_bits x.isLt b
        rw [z] at this
        exact this.2 this.1.symm
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rfl
  · simp at h

/-- `of_int`, of the integer with this sign and magnitude. -/
def ofInt (w : Nat) (below : Bool) (m : Nat) : Option Nat := do
  let w ← width w
  if w ≤ 64 then
    let n := word (limbs m)
    return lowWord (if below then (2 ^ 64 - n) % 2 ^ 64 else n) w
  let low := lowMag 64 (limbs m) w
  return value (2 ^ 64) (if below then negLow 64 (inRoom (w / 64 + 1) low) w else low)

/-- **`BitVec.ofInt`.** -/
theorem of_int_right {w : Nat} {below : Bool} {m r : Nat} (h : ofInt w below m = some r) : (BitVec.ofInt w (signed below m)).toNat = r := by
  have p : 0 < 2 ^ w := Nat.two_pow_pos w
  -- what's to come out
  have e : (signed below m % (2 ^ w : Nat)).toNat = if below then (2 ^ w - m % 2 ^ w) % 2 ^ w else m % 2 ^ w := by
    have := (ediv_right below false m (2 ^ w) p).2
    rw [show signed false (2 ^ w) = ((2 ^ w : Nat) : Int) from rfl] at this
    rw [← this, Int.toNat_natCast]
    have := Nat.mod_lt m p
    cases below
    · simp
    · by_cases z : m % 2 ^ w = 0
      · simp [z]
      · simp only [z, Bool.true_and, bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
        exact (Nat.mod_eq_of_lt (a := 2 ^ w - m % 2 ^ w) (by omega)).symm
  rw [BitVec.toNat_ofInt, e]
  simp only [ofInt, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · rename_i s
      cases h
      rw [word_limbs]
      have d : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 s
      cases below
      · simp only [Bool.false_eq_true, ite_false]
        exact (lowWord_mod s m).symm
      · simp only [ite_true]
        rw [lowWord_mod s]
        -- (`-m` in a word and below the bit)
        have l := Nat.mod_lt m (show 0 < 2 ^ 64 by decide)
        have h1 : (2 ^ 64 - m % 2 ^ 64 + m) % 2 ^ w = 0 := by
          have : 2 ^ 64 - m % 2 ^ 64 + m = 2 ^ 64 * (1 + m / 2 ^ 64) := by have := Nat.div_add_mod m (2 ^ 64); omega
          exact Nat.mod_eq_zero_of_dvd (this ▸ Nat.dvd_trans d ⟨_, rfl⟩)
        rw [Nat.add_mod] at h1
        have h2 := Nat.mod_lt (2 ^ 64 - m % 2 ^ 64) p
        have h3 := Nat.mod_lt m p
        generalize (2 ^ 64 - m % 2 ^ 64) % 2 ^ w = a at *
        generalize m % 2 ^ w = b at *
        by_cases z : a + b < 2 ^ w
        · rw [Nat.mod_eq_of_lt z] at h1
          have : a = 0 := by omega
          have : b = 0 := by omega
          subst_vars
          simp
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
    · cases h
      obtain ⟨v, l, _⟩ := limbs_right m
      obtain ⟨v', l', _⟩ := lowMag_right (w := 64) (by decide) l w
      cases below
      · simp only [Bool.false_eq_true, ite_false]
        rw [v', v]
      · obtain ⟨v'', l'', n⟩ := inRoom_right (n := w / 64 + 1) l'
        simp only [ite_true]
        have : limbsFor 64 w ≤ w / 64 + 1 := by rw [limbsFor]; omega
        rw [(negLow_right (by decide) l'' (by omega) (by omega)).1, v'', v', v, Nat.mod_mod]
  · simp at h

/-- `as_int`: `BitVec.toInt` as Lean defines it, for any number. -/
def asInt (w x : Nat) : Int := if x <<< 1 < 1 <<< w then x else x - ((1 <<< w : Nat) : Int)

theorem asInt_right {w : Nat} (x : BitVec w) : asInt w x.toNat = x.toInt := by
  rw [asInt, BitVec.toInt, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_one, Nat.one_mul, Nat.mul_comm]

/-- `signed_cmp`. -/
def signedCmp (w x y : Nat) : Ordering :=
  if bits x ≤ w ∧ bits y ≤ w then (compare (msb w y) (msb w x)).then (compare x y) else compare (asInt w x) (asInt w y)

theorem compare_of {a b : Nat} {i j : Int} (h : i - j = (a : Int) - b) : compare a b = compare i j := by
  rcases Nat.lt_trichotomy a b with l | l | l
  · rw [Nat.compare_eq_lt.2 l, Int.compare_eq_lt.2 (by omega)]
  · rw [Nat.compare_eq_eq.2 l, Int.compare_eq_eq.2 (by omega)]
  · rw [Nat.compare_eq_gt.2 l, Int.compare_eq_gt.2 (by omega)]

theorem signedCmp_right {w : Nat} (x y : BitVec w) : signedCmp w x.toNat y.toNat = compare x.toInt y.toInt := by
  rw [signedCmp, ite_eq_left ⟨bits_le.2 x.isLt, bits_le.2 y.isLt⟩, msb_right, msb_right, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond]
  have := x.isLt
  have := y.isLt
  cases x.msb <;> cases y.msb <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact compare_of rfl
  · symm; apply Int.compare_eq_gt.2; omega
  · symm; apply Int.compare_eq_lt.2; omega
  · exact compare_of (by omega)

/-- `slt`. -/
def slt (w x y : Nat) : Bool := signedCmp w x y == .lt
/-- `sle`. -/
def sle (w x y : Nat) : Bool := signedCmp w x y != .gt

/-- **`BitVec.slt`.** -/
theorem slt_right {w : Nat} (x y : BitVec w) : slt w x.toNat y.toNat = BitVec.slt x y := by
  rw [slt, signedCmp_right, BitVec.slt, Bool.eq_iff_iff, beq_iff_eq, Int.compare_eq_lt, decide_eq_true_iff]

/-- **`BitVec.sle`.** -/
theorem sle_right {w : Nat} (x y : BitVec w) : sle w x.toNat y.toNat = BitVec.sle x y := by
  rw [sle, signedCmp_right, BitVec.sle, Bool.eq_iff_iff, bne_iff_ne, ne_eq, Int.compare_eq_gt, decide_eq_true_iff, Int.not_lt]

/-! ## Shifts and parts -/

/-- `shift_left`. -/
def shiftLeft (w x s : Nat) : Option Nat := do
  let w ← width w
  if w ≤ s then return 0
  if w ≤ 64 then return lowWord (word (limbs x) <<< s % 2 ^ 64) w
  return value (2 ^ 64) (shlLow 64 (limbs x) s w)

/-- **`BitVec.shiftLeft`.** -/
theorem shift_left_right {w : Nat} (x : BitVec w) (s : Nat) {r : Nat} (h : shiftLeft w x.toNat s = some r) : (BitVec.shiftLeft x s).toNat = r := by
  show (x <<< s).toNat = r
  rw [BitVec.toNat_shiftLeft]
  simp only [shiftLeft, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · rename_i le
      cases h
      rw [Nat.shiftLeft_eq, show 2 ^ s = 2 ^ w * 2 ^ (s - w) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_left_comm, Nat.mul_mod_right]
    · split at h
      · cases h
        rw [word_vector ‹_› x.isLt, lowWord_mod ‹_›]
      · cases h
        obtain ⟨v, l, _⟩ := limbs_right x.toNat
        rw [shlLow_right (by decide) l, v]
  · simp at h

/-- `extract`. -/
def extractLsb (s k x : Nat) : Option Nat := do
  let k ← width k
  if bits x ≤ s then return 0
  if k ≤ 64 then return if k = 0 then 0 else bitsAt 64 (limbs x) s k
  return value (2 ^ 64) (extract 64 (limbs x) s k)

theorem extractLsb_value {s k x r : Nat} (h : extractLsb s k x = some r) : r = x >>> s % 2 ^ k := by
  obtain ⟨v, l, _⟩ := limbs_right x
  simp only [extractLsb, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · rename_i le
      cases h
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (bits_le.1 le), Nat.zero_mod]
    · split at h
      · split at h
        · cases h; subst_vars; simp [Nat.mod_one]
        · cases h; rw [bitsAt_right (by decide) l _ ‹_›, v]
      · cases h
        rw [extract_right (by decide) l, v]
  · simp at h

/-- **`BitVec.extractLsb'`.** -/
theorem extract_right' {n : Nat} (s k : Nat) (x : BitVec n) {r : Nat} (h : extractLsb s k x.toNat = some r) : (BitVec.extractLsb' s k x).toNat = r := by
  rw [BitVec.extractLsb'_toNat, extractLsb_value h]

/-- `append`: the second one's own object for a first one that's 0. -/
def appendTo (m x y : Nat) : Option Nat :=
  if x = 0 then some y else (width m).map fun m => value (2 ^ 64) (append 64 (limbs x) (limbs y) m)

theorem appendTo_value {m x y r : Nat} (h : appendTo m x y = some r) : r = x <<< m ||| y := by
  rw [appendTo] at h
  split at h
  · cases h; subst_vars; simp
  · simp only [width] at h
    split at h
    · cases h
      obtain ⟨v, l, _⟩ := limbs_right x
      obtain ⟨v', l', _⟩ := limbs_right y
      show value (2 ^ 64) (append 64 (limbs x) (limbs y) m) = _
      rw [append_right (by decide) l l', v, v']
    · simp at h

/-- **`BitVec.append`.** -/
theorem append_right' {n m : Nat} (x : BitVec n) (y : BitVec m) {r : Nat} (h : appendTo m x.toNat y.toNat = some r) : (BitVec.append x y).toNat = r := by
  show (x ++ y).toNat = r
  rw [BitVec.toNat_append, appendTo_value h]

/-- `sign_extend`. -/
def signExtend (w v x : Nat) : Option Nat :=
  if v ≤ w then ofNat v x else do
    let below := msb w x
    let w ← width w
    let v ← width v
    if ¬ below then return x
    return value (2 ^ 64) (onesAbove 64 (inRoom (limbsFor 64 v) (limbs x)) w v)

/-- **`BitVec.signExtend`.** -/
theorem sign_extend_right {w : Nat} (v : Nat) (x : BitVec w) {r : Nat} (h : signExtend w v x.toNat = some r) : (BitVec.signExtend v x).toNat = r := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, ← msb_right]
  rw [signExtend] at h
  have lt := x.isLt
  split at h
  · rename_i less
    have := of_nat_right h
    rw [BitVec.toNat_ofNat] at this
    rw [this]
    split
    · have : 2 ^ v ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) less
      omega
    · rfl
  · rename_i more
    have le : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [width] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      split at h
      · simp only [Option.bind_some] at h
        split at h
        · rename_i b
          cases h
          rw [ite_eq_right b, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        · rename_i b
          have b : msb w x.toNat = true := Decidable.not_not.1 b
          simp only [Option.some.injEq] at h
          obtain ⟨e, l, _⟩ := limbs_right x.toNat
          obtain ⟨e', l', n⟩ := inRoom_right (n := limbsFor 64 v) l
          rw [← h, onesAbove_right (by decide) l' (by omega) n, e', e, Nat.mod_eq_of_lt lt]
          simp only [b, ite_true]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · simp at h
    · simp at h

/-- The other side of a number shifted is the other side of the shifted one. -/
theorem other_shift {w x s : Nat} (lt : x < 2 ^ w) (h : s ≤ w) : (2 ^ w - 1 - x) >>> s = 2 ^ (w - s) - 1 - x >>> s := by
  have e : 2 ^ w = 2 ^ s * 2 ^ (w - s) := by rw [← Nat.pow_add]; congr 1; omega
  have p : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have d := Nat.div_add_mod x (2 ^ s)
  have l := Nat.mod_lt x p
  have q : x / 2 ^ s < 2 ^ (w - s) := by rw [Nat.div_lt_iff_lt_mul p, Nat.mul_comm, ← e]; exact lt
  rw [e]
  generalize x / 2 ^ s = t at *
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ (w - s) = t + u + 1 := ⟨2 ^ (w - s) - t - 1, by omega⟩
  rw [hu, show t + u + 1 - 1 - t = u by omega]
  apply Nat.div_eq_of_lt_le
  · have : 2 ^ s * (t + u + 1) = 2 ^ s * t + u * 2 ^ s + 2 ^ s := by grind
    omega
  · have : 2 ^ s * (t + u + 1) = 2 ^ s * t + (u + 1) * 2 ^ s := by grind
    have : 1 * 2 ^ s ≤ (u + 1) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    show _ < (u + 1) * 2 ^ s
    omega

/-- `sshift_right`. -/
def sshiftRight (w x s : Nat) : Option Nat := do
  let below := msb w x
  let w ← width w
  let s := min s w
  let ys := shrMag 64 (limbs x) s
  return value (2 ^ 64) (if below then onesAbove 64 (inRoom (limbsFor 64 w) ys) (w - s) w else ys)

/-- **`BitVec.sshiftRight`.** -/
theorem sshift_right_right {w : Nat} (x : BitVec w) (s : Nat) {r : Nat} (h : sshiftRight w x.toNat s = some r) : (BitVec.sshiftRight x s).toNat = r := by
  rw [BitVec.toNat_sshiftRight, ← msb_right]
  simp only [sshiftRight, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, l, _⟩ := limbs_right x.toNat
    obtain ⟨v', l', _⟩ := shrMag_right (w := 64) (by decide) l (min s w)
    have lt := x.isLt
    -- a shift by more than the width is one by the width
    have cap (y : Nat) (ly : y < 2 ^ w) : y >>> min s w = y >>> s := by
      rcases Nat.le_total s w with h | h
      · rw [Nat.min_eq_left h]
      · have : 2 ^ w ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) h
        rw [Nat.min_eq_right h, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ly, Nat.div_eq_of_lt (by omega)]
    rw [← h]
    split
    · obtain ⟨v'', l'', n⟩ := inRoom_right (n := limbsFor 64 w) l'
      have q : x.toNat >>> min s w < 2 ^ (w - min s w) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show w - min s w + min s w = w by omega]
        exact lt
      rw [onesAbove_right (by decide) l'' (by omega) n, v'', v', v, Nat.mod_eq_of_lt q, ← other_shift lt (by omega), cap _ (by omega)]
    · rw [v', v, cap _ lt]
  · simp at h

/-! ## Rotations -/

/-- `rotate`: the lowest `low` bits above the others: in a word, or `rotate_into`'s two shifts, which lie in one room there. -/
def rotate (w x low : Nat) : Nat :=
  if w ≤ 64 then lowWord (word (limbs x) >>> low ||| word (limbs x) <<< (w - low) % 2 ^ 64) w
  else value (2 ^ 64) (orMag (shrMag 64 (limbs x) low) (shlLow 64 (limbs x) (w - low) w))

theorem rotate_value {w x low : Nat} (lt : x < 2 ^ w) : rotate w x low = x <<< (w - low) % 2 ^ w ||| x >>> low := by
  obtain ⟨v, l, _⟩ := limbs_right x
  have high : x >>> low < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt
  rw [rotate]
  split
  · rename_i h
    have le : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h
    rw [word_limbs, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt le), lowWord, Nat.or_mod_two_pow, Nat.mod_eq_of_lt high, Nat.or_comm,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  · have s := shrMag_right (w := 64) (by decide) l low
    have t := l.take (limbsFor 64 (w - (w - low)))
    have b : Limbs (2 ^ 64) (shlLow 64 (limbs x) (w - low) w) := (keepLow_right (by decide) (shlMag_right (by decide) t (w - low)).2 w).2.1.norm
    rw [(orMag_right (by decide) s.2.1 b).1, s.1, shlLow_right (by decide) l, v, Nat.or_comm]

/-- `rotate_left` and `rotate_right`: none for no bits at all, and for a count that's an object. -/
def rotateLeft (w x n : Nat) : Option Nat := do
  let w ← width w
  if n < 2 ^ 63 ∧ w ≠ 0 then some (rotate w x (w - n % w)) else none
def rotateRight (w x n : Nat) : Option Nat := do
  let w ← width w
  if n < 2 ^ 63 ∧ w ≠ 0 then some (rotate w x (n % w)) else none

/-- **`BitVec.rotateLeft`.** -/
theorem rotate_left_right {w : Nat} (x : BitVec w) (n : Nat) {r : Nat} (h : rotateLeft w x.toNat n = some r) : (BitVec.rotateLeft x n).toNat = r := by
  simp only [rotateLeft, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i c
      have m := Nat.mod_lt n (Nat.pos_of_ne_zero c.2)
      cases h
      rw [rotate_value x.isLt, show w - (w - n % w) = n % w by omega]
      rfl
    · cases h
  · simp at h

/-- **`BitVec.rotateRight`.** -/
theorem rotate_right_right {w : Nat} (x : BitVec w) (n : Nat) {r : Nat} (h : rotateRight w x.toNat n = some r) : (BitVec.rotateRight x n).toNat = r := by
  simp only [rotateRight, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i c
      have m := Nat.mod_lt n (Nat.pos_of_ne_zero c.2)
      cases h
      rw [rotate_value x.isLt, Nat.or_comm]
      rfl
    · cases h
  · simp at h

/-! ## Bit by bit -/

/-- `reverse`. -/
def reversed (w x : Nat) : Option Nat := do
  let w ← width w
  if x = 0 then return 0
  return value (2 ^ 64) (reverse 64 (limbs x) w)

theorem reversed_testBit {w x r : Nat} (lt : x < 2 ^ w) (h : reversed w x = some r) (i : Nat) :
    r.testBit i = (decide (i < w) && x.testBit (w - 1 - i)) := by
  simp only [reversed, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    split at h
    · cases h; subst_vars; simp
    · cases h
      obtain ⟨v, l, n⟩ := limbs_right x
      rw [reverse_right (by decide) l n (by rw [v]; exact lt), v]
  · simp at h

/-- **`BitVec.reverse`.** -/
theorem reverse_right' {w : Nat} (x : BitVec w) {r : Nat} (h : reversed w x.toNat = some r) : (BitVec.reverse x).toNat = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [reversed_testBit x.isLt h, BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  rfl

/-- `clz`. -/
def clz (w x : Nat) : Option Nat := (width w).map (· - bits x)

theorem clz_value {w : Nat} (x : BitVec w) : (BitVec.clz x).toNat = w - bits x.toNat := by
  by_cases hw : w = 0
  · subst hw
    have := x.clz.isLt
    rw [Nat.pow_zero] at this
    omega
  by_cases z : x = 0#w
  · have := BitVec.clz_eq_iff_eq_zero.2 z
    rw [this, z]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, bits, ite_true, Nat.sub_zero]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  · have low := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) z
    have high := BitVec.toNat_lt_two_pow_sub_clz (x := x)
    have less := BitVec.clz_lt_iff_ne_zero.2 z
    have less : x.clz.toNat < w := by
      have := BitVec.lt_def.1 less
      rwa [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self] at this
    have h1 := bits_le.2 high
    have h2 : ¬ bits x.toNat ≤ w - x.clz.toNat - 1 := fun h => by
      have := bits_le.1 h
      rw [show w - x.clz.toNat - 1 = w - 1 - x.clz.toNat by omega] at this
      omega
    omega

/-- **`BitVec.clz`.** -/
theorem clz_right {w : Nat} (x : BitVec w) {r : Nat} (h : clz w x.toNat = some r) : (BitVec.clz x).toNat = r := by
  rw [clz_value]
  simp only [clz, width] at h
  split at h <;> simp_all

/-- `ctz`. -/
def ctz (w x : Nat) : Option Nat := do
  let w ← width w
  return if x = 0 then w else twos 64 (limbs x)

/-- **`BitVec.ctz`.** -/
theorem ctz_right {w : Nat} (x : BitVec w) {r : Nat} (h : ctz w x.toNat = some r) : (BitVec.ctz x).toNat = r := by
  -- (Lean 4.37 defines `ctz` by `Nat.trailingZeros`, and has this as a theorem, as 4.36 has)
  rw [show BitVec.ctz x = (BitVec.reverse x).clz by first | exact BitVec.ctz_eq_reverse_clz | rfl, clz_value]
  have turn (i : Nat) : (BitVec.reverse x).toNat.testBit i = (decide (i < w) && x.toNat.testBit (w - 1 - i)) := by
    rw [BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    rfl
  simp only [ctz, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    split
    · rename_i z
      have : (BitVec.reverse x).toNat = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [turn, z]
        simp
      rw [this]
      rfl
    · rename_i z
      obtain ⟨v, l, _⟩ := limbs_right x.toNat
      obtain ⟨one, below⟩ := twos_lowest l (by rw [v]; omega)
      rw [v] at one below
      generalize twos 64 (limbs x.toNat) = t at *
      have inside : t < w := by
        apply Nat.lt_of_not_le
        intro h
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))] at one
        cases one
      -- the lowest bit of the one is the highest one of the other
      have high : (BitVec.reverse x).toNat < 2 ^ (w - t) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [turn]
        by_cases c : i < w
        · rw [below _ (by omega), Bool.and_false]
        · simp [c]
      have low : 2 ^ (w - t - 1) ≤ (BitVec.reverse x).toNat := by
        apply Nat.ge_two_pow_of_testBit
        rw [turn, show w - 1 - (w - t - 1) = t by omega, one]
        simp; omega
      have h1 := bits_le.2 high
      have h2 : ¬ bits (BitVec.reverse x).toNat ≤ w - t - 1 := fun h => by have := bits_le.1 h; omega
      omega
  · simp at h

/-- `cpop`. -/
def cpop (w x : Nat) : Option Nat := do
  let _ ← width w
  return countOnes (limbs x)

theorem cpopNatRec_ones {w : Nat} (x : BitVec w) (n acc : Nat) : x.cpopNatRec n acc = acc + ones (x.toNat % 2 ^ n) := by
  induction n generalizing acc with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_one, ones]
    rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec, ih, Nat.pow_succ, Nat.mod_mul, ones_append n _ _ (Nat.mod_lt _ (Nat.two_pow_pos n))]
    have : ones (x.toNat / 2 ^ n % 2) = (x.getLsbD n).toNat := by
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (x.toNat / 2 ^ n) (show 0 < 2 by decide)
      generalize x.toNat / 2 ^ n % 2 = b at *
      match b, this with
      | 0, _ => rw [ones]; rfl
      | 1, _ => rw [ones, ones]; rfl
    rw [this]
    omega

/-- **`BitVec.cpop`.** -/
theorem cpop_right {w : Nat} (x : BitVec w) {r : Nat} (h : cpop w x.toNat = some r) : (BitVec.cpop x).toNat = r := by
  obtain ⟨v, l, _⟩ := limbs_right x.toNat
  rw [BitVec.toNat_cpop, cpopNatRec_ones, Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  simp only [cpop, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    rw [← h, countOnes_right (w := 64) l, v]
  · simp at h

/-- `hash`: the limbs mixed from the highest one down, as many as `w` bits take, one at least; of the highest one of more only the bits below the bit `w`.
(`mix_hash` is Lean's `mixHash`.) -/
def hash (w x : Nat) : UInt64 :=
  let n := max (limbsFor 64 w) 1
  let limb (i : Nat) := (limbs x).getD i 0
  let highest := if n = 1 then limb 0 else limb (n - 1) % 2 ^ ((w - 1) % 64 + 1)
  mix (((List.range (n - 1)).map limb ++ [highest]).map Nat.toUInt64)
where
  mix : List UInt64 → UInt64
    | [] => 0
    | [x] => x
    | x :: xs => mixHash x (mix xs)

theorem getD_inRoom (n i : Nat) (xs : List Nat) : (inRoom n xs).getD i 0 = xs.getD i 0 := by
  simp only [inRoom, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_replicate, List.getElem?_eq_none (by omega)]
    split <;> rfl

/-- A list by its places. -/
theorem by_places {xs : List Nat} {n : Nat} (h : xs.length = n + 1) : (List.range n).map (xs.getD · 0) ++ [xs.getD n 0] = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    rw [List.getElem_append]
    split
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    · have : i = n := by simp at *; omega
      subst this
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **`BitVec.hash`.** -/
theorem hash_right {w : Nat} (x : BitVec w) : hash w x.toNat = BitVec.hash x := by
  obtain ⟨v, l, _⟩ := limbs_right x.toNat
  -- the limbs of any number of `w` bits, as many as these take, one at least
  have go : ∀ (n w : Nat) (x : BitVec w) (xs : List Nat), xs.length = n → n = max (limbsFor 64 w) 1 → Limbs (2 ^ 64) xs → value (2 ^ 64) xs = x.toNat →
      hash.mix (xs.map Nat.toUInt64) = BitVec.hash x := by
    intro n
    induction n with
    | zero => intro w x xs _ h; omega
    | succ n ih =>
      intro w x xs hn hw lxs vxs
      match xs, hn with
      | y :: ys, hn =>
        obtain ⟨ly, lys⟩ := Limbs.cons.1 lxs
        rw [value] at vxs
        have low : x.toNat.toUInt64 = y.toUInt64 := by
          apply UInt64.toNat.inj
          simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
          rw [← vxs, Nat.add_mul_mod_self_left]
        rw [BitVec.hash]
        split
        · rename_i small
          have : ys = [] := by
            apply List.length_eq_zero_iff.1
            simp only [List.length_cons] at hn
            rw [limbsFor] at hw
            omega
          subst this
          exact low.symm
        · rename_i big
          have more : ys ≠ [] := by
            intro e
            subst e
            simp only [List.length_cons, List.length_nil] at hn
            rw [limbsFor] at hw
            omega
          have rest : value (2 ^ 64) ys = ((x >>> 64).setWidth (w - 64)).toNat := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← vxs, Nat.add_mul_div_left _ _ (by decide),
              Nat.div_eq_of_lt ly, Nat.zero_add]
            symm
            apply Nat.mod_eq_of_lt
            have := x.isLt
            rw [← vxs, show w = 64 + (w - 64) by omega, Nat.pow_add] at this
            exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ 64) (by omega)
          rw [← ih (w - 64) ((x >>> 64).setWidth (w - 64)) ys (by simpa using hn) (by rw [limbsFor] at hw ⊢; omega) lys rest]
          have low : x.toFin.val.toUInt64 = y.toUInt64 := low
          rw [low]
          cases ys with
          | nil => exact absurd rfl more
          | cons z zs => rfl
  -- so many limbs, and the highest one's bits, are the whole number
  have lt := x.isLt
  have short : (limbs x.toNat).length ≤ max (limbsFor 64 w) 1 := by
    apply Nat.le_of_not_lt
    intro more
    obtain ⟨_, _, n⟩ := limbs_right x.toNat
    have some : limbs x.toNat ≠ [] := by intro e; simp [e] at more
    have h1 := n.le_value (β := 2 ^ 64) some
    rw [v, ← Nat.pow_mul] at h1
    have h2 := Nat.lt_of_le_of_lt h1 lt
    have := (Nat.pow_lt_pow_iff_right (by decide)).1 h2
    rw [limbsFor] at more
    omega
  have room : (inRoom (max (limbsFor 64 w) 1) (limbs x.toNat)).length = max (limbsFor 64 w) 1 := by simp [inRoom]; omega
  have same : (List.range (max (limbsFor 64 w) 1 - 1)).map (fun i => (limbs x.toNat).getD i 0)
      ++ [if max (limbsFor 64 w) 1 = 1 then (limbs x.toNat).getD 0 0
          else (limbs x.toNat).getD (max (limbsFor 64 w) 1 - 1) 0 % 2 ^ ((w - 1) % 64 + 1)]
      = inRoom (max (limbsFor 64 w) 1) (limbs x.toNat) := by
    obtain ⟨v', l', _⟩ := inRoom_right (n := max (limbsFor 64 w) 1) l
    have at_place (i : Nat) : (limbs x.toNat).getD i 0 = (inRoom (max (limbsFor 64 w) 1) (limbs x.toNat)).getD i 0 := (getD_inRoom _ _ _).symm
    simp only [at_place]
    generalize inRoom (max (limbsFor 64 w) 1) (limbs x.toNat) = ys at *
    obtain ⟨m, hm⟩ : ∃ m, max (limbsFor 64 w) 1 = m + 1 := ⟨max (limbsFor 64 w) 1 - 1, by omega⟩
    rw [hm] at room ⊢
    rw [Nat.add_sub_cancel]
    have whole := by_places room
    split
    · have : m = 0 := by omega
      subst this
      exact whole
    · -- the highest limb has only bits below the bit `w`
      have more : 64 * m < w := by rw [limbsFor] at hm; omega
      have most : w ≤ 64 * (m + 1) := by rw [limbsFor] at hm; omega
      have cut : value (2 ^ 64) ys = value (2 ^ 64) ((List.range m).map (ys.getD · 0)) + (2 ^ 64) ^ m * ys.getD m 0 := by
        have := congrArg (value (2 ^ 64)) whole
        rw [value_append] at this
        simp only [List.length_map, List.length_range, value, Nat.mul_zero, Nat.add_zero] at this
        exact this.symm
      have small : ys.getD m 0 < 2 ^ ((w - 1) % 64 + 1) := by
        have e : 2 ^ w = (2 ^ 64) ^ m * 2 ^ ((w - 1) % 64 + 1) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
        apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ 64) ^ m)
        rw [← e]
        omega
      rw [Nat.mod_eq_of_lt small]
      exact whole
  rw [hash]
  simp only
  rw [same]
  exact go _ _ _ _ room rfl (inRoom_right l).2.1 (by rw [(inRoom_right l).1, v])

/-- `adc`: whether the sum has a bit past the width, and what's below that. -/
def adc (w x y : Nat) (c : Bool) : Option (Bool × Nat) := do
  let w ← width w
  let s := addMag (2 ^ 64) (addMag (2 ^ 64) (limbs x) (limbs y)) (if c then [1] else [])
  return (bits (value (2 ^ 64) s) > w, value (2 ^ 64) (keepLow 64 s w))

/-- **`BitVec.adc`.** -/
theorem adc_right {w : Nat} (x y : BitVec w) (c : Bool) {b : Bool} {r : Nat} (h : adc w x.toNat y.toNat c = some (b, r)) :
    (BitVec.adc x y c).1 = b ∧ (BitVec.adc x y c).2.toNat = r := by
  simp only [adc, width] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨v, l, _⟩ := limbs_right x.toNat
    obtain ⟨v', l', _⟩ := limbs_right y.toNat
    obtain ⟨s, ls⟩ := addMag_right (by decide) l l'
    have lc : Limbs (2 ^ 64) (if c then [1] else []) := by cases c <;> simp [Limbs]
    obtain ⟨t, lt⟩ := addMag_right (by decide) ls lc
    have vc : value (2 ^ 64) (if c then [1] else []) = c.toNat := by cases c <;> rfl
    rw [s, v, v', vc] at t
    rw [t] at h1
    rw [(keepLow_right (by decide) lt w).1, t] at h2
    rw [BitVec.adc_spec, ← h1, ← h2]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.carry, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, gt_iff_lt, decide_eq_decide]
      have := @bits_le (x.toNat + y.toNat + c.toNat) w
      omega
    · simp [BitVec.toNat_add]
  · simp at h

end BigNumbers

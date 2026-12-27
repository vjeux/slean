import BigNumbers.Limbs
import Init.Data.Nat.ToString

/-!
# Printing and reading

`to_decimal` and `from_decimal` of `engines/slean-base/src/mag/decimal.rs`, on the numbers that the limbs are, with the powers of ten that they
divide and multiply by. Everything holds for each length up to which a number counts as short: which one is taken is a matter of time alone.

| here | in the code | as read |
|---|---|---|
| `toDecimal`, `powers`, `powers_right` | `engines/slean-base/src/mag/decimal.rs` `to_decimal` | `7a9c9ca0` |
| `write` | `engines/slean-base/src/mag/decimal.rs` `write` | `e991f11e` |
| `writeShort`, `parts` | `engines/slean-base/src/mag/decimal.rs` `write_short` | `49ab8692` |
| `writePart` | `engines/slean-base/src/mag/decimal.rs` `write_part` | `01b5c65c` |
| `powers` | `engines/slean-base/src/mag/decimal.rs` `powers` | `8938d560` |
| `squared` | `engines/slean-base/src/mag/decimal.rs` `Power::squared` | `028b6e5b` |
| `divide_right` | `engines/slean-base/src/mag/decimal.rs` `Power::divide` | `f2cfa983` |
| `read`: `a·p + b` | `engines/slean-base/src/mag/decimal.rs` `Power::times_and` | `4fe43b20` |
| `Nat.ofDigitChars` of up to 19 digits | `engines/slean-base/src/mag/decimal.rs` `word_from_decimal` | `07bf4ade` |
| `read` | `engines/slean-base/src/mag/decimal.rs` `from_decimal` | `d2d1710a` |
| its limbs: `10^(19·k) ≤ β^k` | `engines/slean-base/src/mag/decimal.rs` `decimal_room` | `f07c8cfa` |
| `read` | `engines/slean-base/src/mag/decimal.rs` `from_decimal_into` | `34da82bb` |
| `read` | `engines/slean-base/src/mag/decimal.rs` `read` | `eae0adba` |
| `readShort`, `readTurns` | `engines/slean-base/src/mag/decimal.rs` `read_short` | `366ac5a5` |

What's taken here for the functions that these call: `mul_mag` gives the product, `divrem_mag` the quotient and the remainder, and `div_limb` that of
one limb.
-/

namespace BigNumbers

open Nat (toDigits digitChar)

/-! ## Digits -/

/-- The lowest `w` digits of `n`, with zeros where it has none. -/
def padded (b : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | w + 1, n => padded b w (n / b) ++ [digitChar (n % b)]

theorem padded_length (b w n : Nat) : (padded b w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [padded, ih]

theorem padded_zero (b w : Nat) : padded b w 0 = List.replicate w '0' := by
  induction w with
  | zero => rfl
  | succ w ih => simp [padded, ih, List.replicate_succ', digitChar]

/-- Digits of a high part and of a low one, one behind the other. -/
theorem padded_append {b : Nat} (hb : 0 < b) (v w h l : Nat) (lt : l < b ^ w) : padded b (v + w) (h * b ^ w + l) = padded b v h ++ padded b w l := by
  induction w generalizing l with
  | zero =>
    have : l = 0 := by simpa using lt
    simp [padded, this]
  | succ w ih =>
    have e : h * b ^ (w + 1) + l = b * (h * b ^ w) + l := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    have q : l / b < b ^ w := (Nat.div_lt_iff_lt_mul hb).2 (by rwa [← Nat.pow_succ])
    rw [show v + (w + 1) = (v + w) + 1 by omega, padded, padded, e, Nat.mul_add_div hb, Nat.mul_add_mod, ih _ q, List.append_assoc]

/-- **A number's digits are those of its high part, and then so many of its low one.** -/
theorem toDigits_append {b : Nat} (hb : 1 < b) (w h l : Nat) (hh : 0 < h) (lt : l < b ^ w) :
    toDigits b (h * b ^ w + l) = toDigits b h ++ padded b w l := by
  induction w generalizing l with
  | zero =>
    have : l = 0 := by simpa using lt
    simp [padded, this]
  | succ w ih =>
    have e : h * b ^ (w + 1) + l = b * (h * b ^ w) + l := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    have q : l / b < b ^ w := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [← Nat.pow_succ])
    have big : b ≤ h * b ^ (w + 1) + l := by
      have : b * 1 ≤ b * (h * b ^ w) := Nat.mul_le_mul_left _ (Nat.mul_pos hh (Nat.pow_pos (by omega)))
      omega
    rw [Nat.toDigits_of_base_le hb big, e, Nat.mul_add_div (by omega), Nat.mul_add_mod, ih _ q, padded, List.append_assoc]

/-- Zeros in front of a number's digits, up to `w` of them, are its `w` lowest digits. -/
theorem zeros_toDigits {b : Nat} (hb : 1 < b) {w n : Nat} (lt : n < b ^ w) (hw : 0 < w) :
    List.replicate (w - (toDigits b n).length) '0' ++ toDigits b n = padded b w n := by
  induction w generalizing n with
  | zero => omega
  | succ w ih =>
    by_cases h : n < b
    · rw [Nat.toDigits_of_lt_base h, padded, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, padded_zero]
      simp
    · have q : n / b < b ^ w := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [← Nat.pow_succ])
      have hw : 0 < w := by
        apply Nat.pos_of_ne_zero
        intro e
        subst e
        simp at lt
        omega
      rw [Nat.toDigits_of_base_le hb (by omega), padded, ← ih q hw]
      simp

/-! ## Printing -/

/-- `10^19`. -/
def ten19 : Nat := 10 ^ 19

/-- `write_short`'s loop: the number's digits to the base `10^19`, the lowest one first. -/
def parts (n : Nat) : List Nat := if _h : n = 0 then [] else n % ten19 :: parts (n / ten19)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- `write_short`: the digits of all parts, without the zeros in front of them. -/
def writeShort (n width : Nat) : List Char :=
  let digits := ((parts n).reverse.flatMap (padded 10 19)).dropWhile (· == '0')
  let digits := if digits = [] ∧ width = 0 then ['0'] else digits
  List.replicate (width - digits.length) '0' ++ digits

theorem parts_right (n : Nat) : (parts n).reverse.flatMap (padded 10 19) = padded 10 (19 * (parts n).length) n ∧ n < 10 ^ (19 * (parts n).length) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [parts]
    split
    · rename_i h
      simp [h, padded]
    · rename_i h
      obtain ⟨e, lt⟩ := ih (n / ten19) (Nat.div_lt_self (by omega) (by decide))
      have hl := Nat.mod_lt n (show 0 < ten19 by decide)
      have d : n / ten19 * 10 ^ 19 + n % ten19 = n := by
        have := Nat.div_add_mod n ten19
        rw [Nat.mul_comm] at this
        exact this
      have a := padded_append (b := 10) (by decide) (19 * (parts (n / ten19)).length) 19 (n / ten19) (n % ten19) hl
      rw [d] at a
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, Nat.mul_succ]
      refine ⟨by rw [a, e], ?_⟩
      rw [Nat.pow_add]
      have : (n / ten19 + 1) * 10 ^ 19 ≤ 10 ^ (19 * (parts (n / ten19)).length) * 10 ^ 19 := Nat.mul_le_mul_right _ lt
      rw [Nat.succ_mul] at this
      have : n % ten19 < 10 ^ 19 := hl
      omega

/-- The first digit of a number that isn't 0 isn't 0. -/
theorem toDigits_dropWhile {n : Nat} (h : 0 < n) : (toDigits 10 n).dropWhile (· == '0') = toDigits 10 n := by
  have head : ∃ d ds, toDigits 10 n = d :: ds ∧ d ≠ '0' := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < 10
      · refine ⟨_, [], Nat.toDigits_of_lt_base small, ?_⟩
        intro e
        have := Nat.digitChar_eq_zero.1 e
        omega
      · obtain ⟨d, ds, e, ne⟩ := ih (n / 10) (by omega) (by omega)
        exact ⟨d, ds ++ [digitChar (n % 10)], by rw [Nat.toDigits_of_base_le (by decide) (by omega), e]; rfl, ne⟩
  obtain ⟨d, ds, e, ne⟩ := head
  rw [e, List.dropWhile_cons]
  simp [ne]

/-- **`write_short` writes the digits,** and as many as are wanted. -/
theorem writeShort_right (n width : Nat) : writeShort n width = if width = 0 then toDigits 10 n else
    if n < 10 ^ width then padded 10 width n else toDigits 10 n := by
  obtain ⟨e, lt⟩ := parts_right n
  by_cases z : n = 0
  · subst z
    rw [writeShort, parts]
    by_cases w : width = 0
    · subst w; simp
    · simp [w, padded_zero, Nat.pow_pos]
  · have w : 0 < 19 * (parts n).length := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h] at lt
      omega
    have ds : ((parts n).reverse.flatMap (padded 10 19)).dropWhile (· == '0') = toDigits 10 n := by
      rw [e, ← zeros_toDigits (by decide) lt w, List.dropWhile_append_of_pos (by simp), toDigits_dropWhile (Nat.pos_of_ne_zero z)]
    simp only [writeShort, ds, Nat.toDigits_ne_nil, false_and, ite_false]
    split
    · rename_i h; simp [h]
    · split
      · rename_i h lt
        exact zeros_toDigits (by decide) lt (by omega)
      · rename_i h ge
        have : width < (toDigits 10 n).length := by
          apply Nat.lt_of_not_le
          intro le
          exact ge ((Nat.length_toDigits_le_iff (by decide) (by omega)).1 le)
        rw [Nat.sub_eq_zero_of_le (by omega)]
        rfl

/-- `write_part`'s loop: the digits of `n % 100`, by `PAIRS`, in front of those that are there, and the last one left. -/
def writePairs : Nat → Nat → List Char → List Char
  | 0, n, below => digitChar n :: below
  | k + 1, n, below => writePairs k (n / 100) (digitChar (n % 100 / 10) :: digitChar (n % 100 % 10) :: below)

/-- `write_part`: 19 digits of a word, two at a time from the lowest ones up. -/
def writePart (n : Nat) : List Char := writePairs 9 n []

theorem writePart_right {n : Nat} (h : n < ten19) : writePart n = padded 10 19 n := by
  have turns (k n : Nat) (below : List Char) (lt : n < 10 ^ (2 * k + 1)) : writePairs k n below = padded 10 (2 * k + 1) n ++ below := by
    induction k generalizing n below with
    | zero =>
      have : n < 10 := by simpa using lt
      simp [writePairs, padded, Nat.mod_eq_of_lt this]
    | succ k ih =>
      have q : n / 100 < 10 ^ (2 * k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        have : 10 ^ (2 * (k + 1) + 1) = 10 ^ (2 * k + 1) * 100 := by rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Nat.pow_add]
        omega
      have e : padded 10 (2 * (k + 1) + 1) n = padded 10 (2 * k + 1) (n / 10 / 10) ++ [digitChar (n / 10 % 10)] ++ [digitChar (n % 10)] := rfl
      rw [writePairs, ih _ _ q, e, Nat.div_div_eq_div_mul]
      have e1 : n % 100 / 10 = n / 10 % 10 := by omega
      have e2 : n % 100 % 10 = n % 10 := by omega
      simp [e1, e2]
  rw [writePart, turns 9 n [] h]
  simp

/-- `write`: `n < 10^(19·2^k)` with zeros in front of it where `all` are wanted. `short` says which numbers `write_short` writes. -/
def write (short : Nat → Bool) : Nat → Nat → Bool → List Char
  | 0, n, all => writeShort n (if all then 19 else 0)
  | k + 1, n, all =>
    if short n then writeShort n (if all then 19 * 2 ^ (k + 1) else 0) else
    let p := 10 ^ (19 * 2 ^ k)
    let high := n / p
    let low := n % p
    let allLow := all || high != 0
    (if allLow then write short k high all else []) ++ write short k low allLow

/-- **`write` writes the digits,** wherever a number is taken for short. -/
theorem write_right (short : Nat → Bool) (k n : Nat) (all : Bool) (lt : n < 10 ^ (19 * 2 ^ k)) :
    write short k n all = if all then padded 10 (19 * 2 ^ k) n else toDigits 10 n := by
  induction k generalizing n all with
  | zero =>
    rw [write, writeShort_right]
    cases all <;> simp_all
  | succ k ih =>
    rw [write]
    have wide : 0 < 19 * 2 ^ (k + 1) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    split
    · rw [writeShort_right]
      cases all
      · simp
      · simp only [ite_true, lt]
        split
        · omega
        · rfl
    · have twice : 19 * 2 ^ (k + 1) = 19 * 2 ^ k + 19 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have pos : 0 < 10 ^ (19 * 2 ^ k) := Nat.pow_pos (by decide)
      have hl := Nat.mod_lt n pos
      have hh : n / 10 ^ (19 * 2 ^ k) < 10 ^ (19 * 2 ^ k) := by
        rw [Nat.div_lt_iff_lt_mul pos, ← Nat.pow_add, ← twice]; exact lt
      have d : n / 10 ^ (19 * 2 ^ k) * 10 ^ (19 * 2 ^ k) + n % 10 ^ (19 * 2 ^ k) = n := by
        have := Nat.div_add_mod n (10 ^ (19 * 2 ^ k))
        rwa [Nat.mul_comm] at this
      simp only
      rw [ih _ _ hl, ih _ _ hh]
      generalize hq : n / 10 ^ (19 * 2 ^ k) = high at *
      generalize hr : n % 10 ^ (19 * 2 ^ k) = low at *
      cases all
      · by_cases z : high = 0
        · subst z
          simp only [Nat.zero_mul, Nat.zero_add] at d
          simp [d]
        · have := toDigits_append (b := 10) (by decide) (19 * 2 ^ k) high low (by omega) hl
          rw [d] at this
          simp [z, this]
      · have := padded_append (b := 10) (by decide) (19 * 2 ^ k) (19 * 2 ^ k) high low hl
        rw [d] at this
        simp [twice, this]

/-- `powers`: the square of a power of ten, and its bits, of which the lowest ones are 0. -/
theorem squared (k : Nat) : 10 ^ (19 * 2 ^ k) * 10 ^ (19 * 2 ^ k) = 10 ^ (19 * 2 ^ (k + 1)) := by
  rw [← Nat.pow_add, Nat.pow_succ]; congr 1; omega

/-- `Power::divide`: a power whose lowest limbs are 0 divides the limbs above these alone. -/
theorem divide_right {β : Nat} (hβ : 0 < β) (z d n : Nat) :
    n / (d * β ^ z) = n / β ^ z / d ∧ n % (d * β ^ z) = n / β ^ z % d * β ^ z + n % β ^ z := by
  have hz : 0 < β ^ z := Nat.pow_pos hβ
  refine ⟨by rw [Nat.mul_comm, Nat.div_div_eq_div_mul], ?_⟩
  rw [Nat.mul_comm d, Nat.mod_mul]
  rw [Nat.mul_comm (β ^ z), Nat.add_comm]

/-- `to_decimal`, for a number that isn't short: with as many powers as its length asks for. -/
def toDecimal (short : Nat → Bool) (k n : Nat) : String := String.ofList (if short n then writeShort n 0 else write short k n false)

/-- **`to_decimal` prints what Lean's `Nat.repr` does.** -/
theorem toDecimal_right (short : Nat → Bool) {k n : Nat} (lt : n < 10 ^ (19 * 2 ^ k)) : toDecimal short k n = Nat.repr n := by
  rw [toDecimal, write_right _ _ _ _ lt, writeShort_right]
  simp [Nat.repr]

/-- The limbs of a number: how many it has. -/
def size (β : Nat) (n : Nat) : Nat := if _h : n = 0 ∨ β ≤ 1 then 0 else size β (n / β) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem lt_size {β : Nat} (hβ : 1 < β) (n : Nat) : n < β ^ size β n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [size]
    split
    · have : n = 0 := by omega
      simp [this]
    · have := ih (n / β) (Nat.div_lt_self (by omega) hβ)
      rwa [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ] at this

theorem size_le {β : Nat} (hβ : 1 < β) {n : Nat} (hn : 0 < n) : β ^ (size β n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [size]
    split
    · omega
    · by_cases h : n / β = 0
      · rw [h, size]
        simp; omega
      · have := ih (n / β) (Nat.div_lt_self hn hβ) (Nat.pos_of_ne_zero h)
        have more : 0 < size β (n / β) := by
          rw [size]
          simp only [h, false_or, Nat.not_le.2 hβ, dite_false]
          exact Nat.succ_pos _
        have more : size β (n / β) = size β (n / β) - 1 + 1 := by omega
        rw [Nat.add_sub_cancel, more, Nat.pow_succ]
        exact (Nat.le_div_iff_mul_le (by omega)).1 this

/-- `powers`, as `to_decimal` asks for them: how many there are from the one with `10^(19·2^k)` on, where the next one is made as long as twice the
limbs of the last one are fewer than `len + 2`. `fuel` is more than are ever made. -/
def powers (β len : Nat) : (fuel : Nat) → (k : Nat) → Nat
  | 0, k => k + 1
  | fuel + 1, k => if 2 * size β (10 ^ (19 * 2 ^ k)) < len + 2 then powers β len fuel (k + 1) else k + 1

/-- **There are enough of them:** the number is below the square of the last one. -/
theorem powers_right {β : Nat} (hβ : 1 < β) (hβ' : β ≤ 2 ^ 64) {n : Nat} (fuel k : Nat) (h : size β n ≤ fuel + k) :
    n < 10 ^ (19 * 2 ^ powers β (size β n) fuel k) := by
  have last {k : Nat} (stop : size β n ≤ 2 * (size β (10 ^ (19 * 2 ^ k)) - 1)) : n < 10 ^ (19 * 2 ^ (k + 1)) := by
    have h0 := lt_size hβ n
    have h1 : β ^ size β n ≤ β ^ (size β (10 ^ (19 * 2 ^ k)) - 1 + (size β (10 ^ (19 * 2 ^ k)) - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := size_le hβ (n := 10 ^ (19 * 2 ^ k)) (Nat.pow_pos (by decide))
    have h3 := Nat.mul_le_mul h2 h2
    rw [← Nat.pow_add, squared] at h3
    omega
  induction fuel generalizing k with
  | zero =>
    -- (`10^(19·2^k)` has more than `k` limbs)
    have big : β ^ k ≤ 10 ^ (19 * 2 ^ k) := by
      have h1 : β ^ k ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_left hβ' k
      have h2 : (2 ^ 63) ^ 2 ^ k ≤ (10 ^ 19) ^ 2 ^ k := Nat.pow_le_pow_left (by decide) _
      have h3 : 64 * k ≤ 63 * 2 ^ k := by
        clear last h h1 h2
        induction k with
        | zero => decide
        | succ k ih =>
          have := Nat.two_pow_pos k
          by_cases z : k = 0
          · subst z; decide
          · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.pow_succ]; omega
      rw [← Nat.pow_mul] at h1
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
      have h4 : 2 ^ (64 * k) ≤ 2 ^ (63 * 2 ^ k) := Nat.pow_le_pow_right (by decide) h3
      omega
    have more : k < size β (10 ^ (19 * 2 ^ k)) := by
      have := lt_size hβ (10 ^ (19 * 2 ^ k))
      exact (Nat.pow_lt_pow_iff_right hβ).1 (Nat.lt_of_le_of_lt big this)
    rw [powers]
    by_cases z : size β n = 0
    · have := lt_size hβ n
      rw [z] at this
      have : n = 0 := by simpa using this
      rw [this]
      exact Nat.pow_pos (by decide)
    · apply last
      omega
  | succ fuel ih =>
    rw [powers]
    split
    · exact ih _ (by omega)
    · exact last (by omega)

/-! ## Reading -/

theorem ofDigitChars_append (b : Nat) (xs ys : List Char) (init : Nat) :
    Nat.ofDigitChars b (xs ++ ys) init = Nat.ofDigitChars b xs init * b ^ ys.length + Nat.ofDigitChars b ys 0 := by
  have up (ys : List Char) (init : Nat) : Nat.ofDigitChars b ys init = init * b ^ ys.length + Nat.ofDigitChars b ys 0 := by
    induction ys generalizing init with
    | nil => simp [Nat.ofDigitChars]
    | cons y ys ih =>
      have e (i : Nat) : Nat.ofDigitChars b (y :: ys) i = Nat.ofDigitChars b ys (b * i + (y.toNat - '0'.toNat)) := rfl
      rw [e, e, ih, ih (b * 0 + _), List.length_cons, Nat.pow_succ]
      grind
  rw [← up, Nat.ofDigitChars, List.foldl_append]
  rfl

/-- `read_short`'s loop: `a·10^19` and the next 19 digits. -/
def readTurns : List Char → Nat → Nat
  | ds, a => if ds.length < 19 then a else readTurns (ds.drop 19) (a * ten19 + Nat.ofDigitChars 10 (ds.take 19) 0)
termination_by ds => ds.length
decreasing_by simp; omega

/-- `read_short`: first as many digits as are left over by 19. -/
def readShort (ds : List Char) : Nat := readTurns (ds.drop (ds.length % 19)) (Nat.ofDigitChars 10 (ds.take (ds.length % 19)) 0)

theorem readTurns_right (ds : List Char) (a : Nat) (h : ds.length % 19 = 0) : readTurns ds a = Nat.ofDigitChars 10 ds a := by
  induction hn : ds.length using Nat.strongRecOn generalizing ds a with
  | ind n ih =>
    rw [readTurns]
    split
    · have : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rfl
    · rw [ih (ds.drop 19).length (by simp; omega) _ _ (by simp; omega) rfl]
      conv => rhs; rw [← List.take_append_drop 19 ds, ofDigitChars_append]
      have l : (ds.take 19).length = 19 := by simp; omega
      have e := ofDigitChars_append 10 [] (ds.take 19) a
      rw [List.nil_append, l] at e
      have f := ofDigitChars_append 10 [] (ds.drop 19) (a * ten19 + Nat.ofDigitChars 10 (ds.take 19) 0)
      rw [List.nil_append] at f
      rw [e, f]
      rfl

theorem readShort_right (ds : List Char) : readShort ds = Nat.ofDigitChars 10 ds 0 := by
  rw [readShort, readTurns_right _ _ (by simp; omega)]
  conv => rhs; rw [← List.take_append_drop (ds.length % 19) ds]
  rw [Nat.ofDigitChars, Nat.ofDigitChars, Nat.ofDigitChars, List.foldl_append]

/-- `read`: `split` says of a number of digits how many of them the low part gets, a `19·2^k` that leaves a high one, or none where the digits are few. -/
def read (split : Nat → Option Nat) (ds : List Char) : Nat :=
  match split ds.length with
  | some low => if _h : 0 < low ∧ low < ds.length then
      let at' := ds.length - low
      read split (ds.take at') * 10 ^ low + read split (ds.drop at')
    else readShort ds
  | none => readShort ds
termination_by ds.length
decreasing_by all_goals simp; omega

/-- **`read` reads the number,** wherever the digits are split. -/
theorem read_right (split : Nat → Option Nat) (ds : List Char) : read split ds = Nat.ofDigitChars 10 ds 0 := by
  induction hn : ds.length using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    rw [read]
    split
    · rename_i low _
      split
      · rename_i h
        simp only
        rw [ih _ (by simp; omega) (ds.take (ds.length - low)) rfl, ih _ (by simp; omega) (ds.drop (ds.length - low)) rfl]
        conv => rhs; rw [← List.take_append_drop (ds.length - low) ds, ofDigitChars_append]
        rw [show (ds.drop (ds.length - low)).length = low by simp; omega]
      · exact readShort_right ds
    · exact readShort_right ds

/-- `digits_of`: the digits of a text, whose `_` stand behind digits alone, and its last character is a digit; none for another text. `last` says whether
the character before was a digit. -/
def digitsOf (last : Bool) : List Char → Option (List Char)
  | [] => if last then some [] else none
  | c :: cs =>
    if c = '_' then if last then digitsOf false cs else none
    else if c.isDigit then (digitsOf true cs).map (c :: ·) else none

/-- `str_to_nat`. -/
def strToNat (split : Nat → Option Nat) (cs : List Char) : Option Nat := (digitsOf false cs).map (read split)

end BigNumbers

import BigNumbers.Powers
import BigNumbers.Signs

/-!
# Numbers of so many bits

What stays of a number below a bit, complements and negatives there, bits turned round and counted, and digits that are bits. `Vectors` says what
`BitVec`'s functions are by them. `sub_from` is `difference`, and Rust's `!`, `reverse_bits` and `count_ones` are taken for what they are (`2^64 - 1 - x`,
`turned`, `ones`).

| here | in the code | as read |
|---|---|---|
| `limbsFor` | `engines/slean-base/src/mag/bits.rs` `limbs_for` | `f22a836a` |
| `keepLow` | `engines/slean-base/src/mag/bits.rs` `keep_low` | `245f5234` |
| `lowMag` | `engines/slean-base/src/mag/bits.rs` `low_mag_into` | `39e4ae9a` |
| `notLow` | `engines/slean-base/src/mag/bits.rs` `not_low` | `b69a1ba4` |
| `negLow` | `engines/slean-base/src/mag/bits.rs` `neg_low` | `fa953594` |
| `subLow` | `engines/slean-base/src/mag/bits.rs` `sub_low_into` | `d9b62171` |
| `shlLow` | `engines/slean-base/src/mag/bits.rs` `shl_low_into` | `22826ef8` |
| `extract` | `engines/slean-base/src/mag/bits.rs` `extract_into` | `dc24e136` |
| `append` | `engines/slean-base/src/mag/bits.rs` `append_into` | `33a7a121` |
| `onesAbove` | `engines/slean-base/src/mag/bits.rs` `ones_above` | `b7b64393` |
| `reverse` | `engines/slean-base/src/mag/bits.rs` `reverse_into` | `8364113d` |
| `countOnes` | `engines/slean-base/src/mag/bits.rs` `count_ones` | `22a2ed54` |
| `twos` | `engines/slean-base/src/mag/bits.rs` `trailing_zeros` | `96f8c0da` |
| `bitsAt` | `engines/slean-base/src/mag/bits.rs` `bits_at` | `95da43e8` |
| `digitsByBits` | `engines/slean-base/src/mag/bits.rs` `digits_by_bits` | `10b56b89` |
-/

namespace BigNumbers

/-! ## Below a bit -/

/-- `limbs_for`. -/
def limbsFor (w k : Nat) : Nat := (k + (w - 1)) / w

theorem le_limbsFor {w : Nat} (hw : 0 < w) (k : Nat) : k ≤ w * limbsFor w k := by
  have := Nat.div_add_mod (k + (w - 1)) w
  have := Nat.mod_lt (k + (w - 1)) hw
  rw [limbsFor]
  omega

/-- What so many limbs hold is a multiple of what so many bits do. -/
theorem split_pow {w k n : Nat} (h : k ≤ w * n) : (2 ^ w) ^ n = 2 ^ k * 2 ^ (w * n - k) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega

/-- `keep_low`: `x & ((1 << i) - 1)` is `x % 2 ^ i`. -/
def keepLow (w : Nat) (xs : List Nat) (k : Nat) : List Nat :=
  match xs.drop (k / w) with
  | [] => xs
  | top :: above => xs.take (k / w) ++ top % 2 ^ (k % w) :: List.replicate above.length 0

/-- **`keep_low` is the remainder by a power of two.** -/
theorem keepLow_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (k : Nat) :
    value (2 ^ w) (keepLow w xs k) = value (2 ^ w) xs % 2 ^ k ∧ Limbs (2 ^ w) (keepLow w xs k) ∧ (keepLow w xs k).length = xs.length := by
  have e : 2 ^ k = (2 ^ w) ^ (k / w) * 2 ^ (k % w) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have cut := value_take_drop (β := 2 ^ w) xs (k / w)
  have lxs := hx.drop (k / w)
  rw [keepLow]
  cases h : xs.drop (k / w) with
  | nil =>
    refine ⟨(Nat.mod_eq_of_lt ?_).symm, hx, rfl⟩
    have few : xs.length ≤ k / w := by simpa using h
    have h1 := value_lt hx
    have h2 : (2 ^ w) ^ xs.length ≤ (2 ^ w) ^ (k / w) := Nat.pow_le_pow_right (Nat.two_pow_pos _) few
    have h3 : (2 ^ w) ^ (k / w) * 1 ≤ (2 ^ w) ^ (k / w) * 2 ^ (k % w) := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    simp only
    omega
  | cons x above =>
    rw [h] at cut lxs
    obtain ⟨lx, _⟩ := Limbs.cons.1 lxs
    have more : k / w < xs.length := by
      apply Decidable.byContradiction
      intro n
      rw [List.drop_eq_nil_of_le (by omega)] at h
      cases h
    have len : (xs.take (k / w)).length = k / w := by simp; omega
    have low := value_lt (hx.take (k / w))
    rw [len] at low cut
    rw [value] at cut
    refine ⟨?_, Limbs.append.2 ⟨hx.take _, Limbs.cons.2 ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) lx, Limbs.zeros (Nat.two_pow_pos _) _⟩⟩, ?_⟩
    · have pos : 0 < (2 ^ w) ^ (k / w) := Nat.pow_pos (Nat.two_pow_pos _)
      have div : 2 ^ w = 2 ^ (k % w) * 2 ^ (w - k % w) := by
        rw [← Nat.pow_add]; congr 1
        have := Nat.mod_lt k hw
        omega
      rw [value_append, len, value, value_zeros, Nat.mul_zero, Nat.add_zero, e, Nat.mod_mul, cut, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low,
        Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt low, Nat.zero_add]
      congr 2
      conv => rhs; rw [div, Nat.mul_assoc]
      exact (Nat.add_mul_mod_self_left _ _ _).symm
    · have := congrArg List.length h
      simp at this ⊢
      omega

/-- What so many limbs leave out doesn't matter below a bit that they reach. -/
theorem take_mod {w : Nat} {xs : List Nat} {k n : Nat} (h : k ≤ w * n) : value (2 ^ w) (xs.take n) % 2 ^ k = value (2 ^ w) xs % 2 ^ k := by
  by_cases l : xs.length ≤ n
  · rw [List.take_of_length_le l]
  · have cut := value_take_drop (β := 2 ^ w) xs n
    rw [show (xs.take n).length = n by simp; omega, split_pow h, Nat.mul_assoc] at cut
    rw [cut, Nat.add_mul_mod_self_left]

/-- `low_mag_into`. -/
def lowMag (w : Nat) (xs : List Nat) (k : Nat) : List Nat := norm (keepLow w (xs.take (k / w + 1)) k)

/-- **`low_mag` is the remainder by a power of two.** -/
theorem lowMag_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (k : Nat) :
    value (2 ^ w) (lowMag w xs k) = value (2 ^ w) xs % 2 ^ k ∧ Limbs (2 ^ w) (lowMag w xs k) ∧ Normal (lowMag w xs k) := by
  obtain ⟨v, l, _⟩ := keepLow_right hw (hx.take (k / w + 1)) k
  refine ⟨?_, l.norm, norm_normal _⟩
  rw [lowMag, value_norm, v, take_mod]
  have := Nat.div_add_mod k w
  have := Nat.mod_lt k hw
  rw [Nat.mul_succ]
  omega

/-! ## The other side -/

theorem value_not {β : Nat} {xs : List Nat} (hx : Limbs β xs) : value β (xs.map (β - 1 - ·)) + value β xs + 1 = β ^ xs.length ∧ Limbs β (xs.map (β - 1 - ·)) := by
  induction xs with
  | nil => exact ⟨rfl, .nil⟩
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    obtain ⟨v, l⟩ := ih lxs
    refine ⟨?_, Limbs.cons.2 ⟨show β - 1 - x < β by omega, l⟩⟩
    simp only [List.map_cons, value, List.length_cons, Nat.pow_succ, ← v]
    have : (value β (xs.map (β - 1 - ·)) + value β xs + 1) * β = β * value β (xs.map (β - 1 - ·)) + β * value β xs + β := by grind
    omega

/-- Two numbers that make up a multiple of `P`, less one, make up `P` less one in what they have beside multiples of it. -/
theorem other_mod {c t P q : Nat} (hP : 0 < P) (h : c + t + 1 = P * q) : c % P = P - 1 - t % P := by
  have h1 := Nat.mod_lt c hP
  have h2 := Nat.mod_lt t hP
  have d : P ∣ c % P + t % P + 1 := by
    have h3 := Nat.div_add_mod c P
    have h4 := Nat.div_add_mod t P
    refine ⟨q - (c / P + t / P), ?_⟩
    rw [Nat.mul_sub, Nat.mul_add, ← h]
    omega
  obtain ⟨m, hm⟩ := d
  match m, hm with
  | 0, hm => simp at hm
  | 1, hm => omega
  | m + 2, hm =>
    have : P * (m + 2) = P * m + 2 * P := by grind
    omega

/-- `not_low`. -/
def notLow (w : Nat) (xs : List Nat) (k : Nat) : List Nat :=
  keepLow w ((xs.take (limbsFor w k)).map (2 ^ w - 1 - ·) ++ xs.drop (limbsFor w k)) k

theorem notLow_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) {k : Nat} (room : limbsFor w k ≤ xs.length) :
    value (2 ^ w) (notLow w xs k) = 2 ^ k - 1 - value (2 ^ w) xs % 2 ^ k ∧ Limbs (2 ^ w) (notLow w xs k) ∧ (notLow w xs k).length = xs.length := by
  have hk := le_limbsFor hw k
  rw [notLow]
  generalize limbsFor w k = n at *
  obtain ⟨v, l⟩ := value_not (hx.take n)
  have len : (xs.take n).length = n := by simp; omega
  have s : Limbs (2 ^ w) ((xs.take n).map (2 ^ w - 1 - ·) ++ xs.drop n) := Limbs.append.2 ⟨l, hx.drop _⟩
  obtain ⟨v', l', n'⟩ := keepLow_right hw s k
  refine ⟨?_, l', by rw [n']; simp; omega⟩
  rw [len, split_pow hk] at v
  have pos : 0 < 2 ^ k := Nat.two_pow_pos _
  rw [v', value_append, List.length_map, len, split_pow hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, other_mod pos v, take_mod hk]

/-- `neg_low`: one less, and then the other side. -/
def negLow (w : Nat) (xs : List Nat) (k : Nat) : List Nat := notLow w (difference (2 ^ w) xs [1]).1 k

theorem negLow_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) {k : Nat} (room : limbsFor w k ≤ xs.length) (some : 0 < xs.length) :
    value (2 ^ w) (negLow w xs k) = (2 ^ k - value (2 ^ w) xs % 2 ^ k) % 2 ^ k ∧ Limbs (2 ^ w) (negLow w xs k) ∧ (negLow w xs k).length = xs.length := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨v, n, l⟩ := difference_right h1 (a := xs) (b := [1]) some hx (Limbs.cons.2 ⟨h1, .nil⟩)
  obtain ⟨v', l', n'⟩ := notLow_right hw l (k := k) (by omega)
  refine ⟨?_, l', by rw [negLow, n', n]⟩
  have pos : 0 < 2 ^ k := Nat.two_pow_pos _
  have reach : k ≤ w * xs.length := Nat.le_trans (le_limbsFor hw k) (Nat.mul_le_mul_left _ room)
  rw [negLow, v']
  simp only [value, Nat.mul_zero, Nat.add_zero] at v
  -- below the bit it's one less there too, or all ones
  have less : ((value (2 ^ w) (difference (2 ^ w) xs [1]).1) % 2 ^ k + 1) % 2 ^ k = value (2 ^ w) xs % 2 ^ k := by
    rw [Nat.mod_add_mod, v, split_pow reach, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have lt := Nat.mod_lt (value (2 ^ w) (difference (2 ^ w) xs [1]).1) pos
  generalize value (2 ^ w) (difference (2 ^ w) xs [1]).1 % 2 ^ k = d at *
  generalize value (2 ^ w) xs % 2 ^ k = x at *
  by_cases top : d + 1 = 2 ^ k
  · rw [top, Nat.mod_self] at less
    rw [← less, Nat.sub_zero, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at less
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Sums and shifts there -/

/-- `sub_low_into`: the difference, or what's to its other side of the one the other way round, which has zeros above it in the room of `n` limbs. -/
def subLow (w : Nat) (xs ys : List Nat) (k : Nat) : List Nat :=
  if cmpMag xs ys ≠ .lt then subMag (2 ^ w) xs ys
  else norm (negLow w ((difference (2 ^ w) ys xs).1 ++ List.replicate (limbsFor w k - ys.length) 0) k)

theorem subLow_right {w : Nat} (hw : 0 < w) {xs ys : List Nat} (hx : Held (2 ^ w) xs) (hy : Held (2 ^ w) ys) {k : Nat} (lx : value (2 ^ w) xs < 2 ^ k)
    (ly : value (2 ^ w) ys < 2 ^ k) : value (2 ^ w) (subLow w xs ys k) = (2 ^ k - value (2 ^ w) ys + value (2 ^ w) xs) % 2 ^ k := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  rw [subLow, cmpMag_right (by omega) hx.1 hy.1 hx.2 hy.2]
  split
  · rename_i h
    have le : value (2 ^ w) ys ≤ value (2 ^ w) xs := by
      apply Nat.le_of_not_lt
      intro l
      exact h (Nat.compare_eq_lt.2 l)
    rw [(subMag_right h1 (length_le (by omega) hx hy le) le hx.1 hy.1).1,
      show 2 ^ k - value (2 ^ w) ys + value (2 ^ w) xs = value (2 ^ w) xs - value (2 ^ w) ys + 2 ^ k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    have less : value (2 ^ w) xs < value (2 ^ w) ys := by
      apply Nat.compare_eq_lt.1
      exact Decidable.not_not.1 h
    have short := length_le (by omega) hy hx (Nat.le_of_lt less)
    obtain ⟨v, n, l⟩ := difference_right h1 short hy.1 hx.1
    have no : (difference (2 ^ w) ys xs).2 = false := by
      have := difference_borrow h1 short hy.1 hx.1
      cases h : (difference (2 ^ w) ys xs).2 with
      | false => rfl
      | true => have := this.1 h; omega
    rw [no] at v
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
    have some : 0 < ys.length := by
      apply List.length_pos_iff.2
      intro e
      subst e
      simp [value] at less
    have s : Limbs (2 ^ w) ((difference (2 ^ w) ys xs).1 ++ List.replicate (limbsFor w k - ys.length) 0) := Limbs.append.2 ⟨l, Limbs.zeros (by omega) _⟩
    have e : (value (2 ^ w) ys - value (2 ^ w) xs) % 2 ^ k = value (2 ^ w) ys - value (2 ^ w) xs := Nat.mod_eq_of_lt (by omega)
    rw [value_norm, (negLow_right hw s (by simp; omega) (by simp; omega)).1, value_append, value_zeros, Nat.mul_zero, Nat.add_zero,
      show value (2 ^ w) (difference (2 ^ w) ys xs).1 = value (2 ^ w) ys - value (2 ^ w) xs by omega, e]
    congr 1
    omega

/-- `shl_low_into`: only the limbs that something stays of. -/
def shlLow (w : Nat) (xs : List Nat) (s k : Nat) : List Nat := norm (keepLow w (shlMag w (xs.take (limbsFor w (k - s))) s) k)

theorem shlLow_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (s k : Nat) :
    value (2 ^ w) (shlLow w xs s k) = value (2 ^ w) xs <<< s % 2 ^ k := by
  have t := hx.take (limbsFor w (k - s))
  rw [shlLow, value_norm, (keepLow_right hw (shlMag_right hw t s).2 k).1, (shlMag_right hw t s).1, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  by_cases h : k ≤ s
  · have none (x : Nat) : x * 2 ^ s % 2 ^ k = 0 := by
      rw [show 2 ^ s = 2 ^ k * 2 ^ (s - k) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_left_comm, Nat.mul_mod_right]
    rw [none, none]
  · rw [show 2 ^ k = 2 ^ (k - s) * 2 ^ s by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, take_mod (le_limbsFor hw _)]

/-- `extract_into`: only the limbs up to its last bit. -/
def extract (w : Nat) (xs : List Nat) (s k : Nat) : List Nat := norm (keepLow w (shrMag w (xs.take (limbsFor w (s + k))) s) k)

theorem extract_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (s k : Nat) :
    value (2 ^ w) (extract w xs s k) = value (2 ^ w) xs >>> s % 2 ^ k := by
  have t := hx.take (limbsFor w (s + k))
  rw [extract, value_norm, (keepLow_right hw (shrMag_right hw t s).2.1 k).1, (shrMag_right hw t s).1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_add, take_mod (le_limbsFor hw _)]

/-- `append_into`: the second one has no more limbs than the first one gets by the shift. -/
def append (w : Nat) (xs ys : List Nat) (s : Nat) : List Nat := orMag (shlMag w xs s) ys

theorem append_right {w : Nat} (hw : 0 < w) {xs ys : List Nat} (hx : Limbs (2 ^ w) xs) (hy : Limbs (2 ^ w) ys) (s : Nat) :
    value (2 ^ w) (append w xs ys s) = value (2 ^ w) xs <<< s ||| value (2 ^ w) ys := by
  rw [append, (orMag_right hw (shlMag_right hw hx s).2 hy).1, (shlMag_right hw hx s).1]

/-- `ones_above`. -/
def onesAbove (w : Nat) (xs : List Nat) (k m : Nat) : List Nat := notLow w (notLow w xs k) m

theorem onesAbove_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) {k m : Nat} (h : k ≤ m) (room : limbsFor w m ≤ xs.length) :
    value (2 ^ w) (onesAbove w xs k m) = 2 ^ m - 1 - (2 ^ k - 1 - value (2 ^ w) xs % 2 ^ k) := by
  have less : limbsFor w k ≤ limbsFor w m := Nat.div_le_div_right (by omega)
  obtain ⟨v, l, n⟩ := notLow_right hw hx (k := k) (by omega)
  rw [onesAbove, (notLow_right hw l (k := m) (by omega)).1, v]
  have : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
  have : 0 < 2 ^ k := Nat.two_pow_pos _
  rw [Nat.mod_eq_of_lt (by omega)]

/-! ## One by one -/

/-- `reverse_bits`: the lowest `w` bits of a number the other way round. -/
def turned : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => 2 ^ w * (x % 2) + turned w (x / 2)

theorem turned_lt (w x : Nat) : turned w x < 2 ^ w := by
  induction w generalizing x with
  | zero => simp [turned]
  | succ w ih =>
    rw [turned, Nat.pow_succ]
    have := ih (x / 2)
    have : 2 ^ w * (x % 2) ≤ 2 ^ w * 1 := Nat.mul_le_mul_left _ (by omega)
    omega

theorem testBit_turned (w x i : Nat) : (turned w x).testBit i = (decide (i < w) && x.testBit (w - 1 - i)) := by
  induction w generalizing x i with
  | zero => simp [turned]
  | succ w ih =>
    rw [turned, Nat.testBit_two_pow_mul_add _ (turned_lt ..)]
    by_cases h : i < w
    · simp only [h, ite_true, ih, show i < w + 1 by omega, decide_true, Bool.true_and]
      rw [show w + 1 - 1 - i = w - 1 - i + 1 by omega, Nat.testBit_succ]
    · simp only [h, ite_false]
      by_cases e : i = w
      · subst e
        simp [Nat.testBit_zero]
      · have : 0 < i - w := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : x % 2 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) this))]
        simp; omega

/-- `reverse_into`: up to the top of the room, and then all of that the other way round. -/
def reverse (w : Nat) (xs : List Nat) (k : Nat) : List Nat :=
  let n := limbsFor w k
  let up := shlMag w xs (n * w - k)
  norm (((up ++ List.replicate (n - up.length) 0).reverse).map (turned w))

theorem reverse_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (nx : Normal xs) {k : Nat} (lt : value (2 ^ w) xs < 2 ^ k) (i : Nat) :
    (value (2 ^ w) (reverse w xs k)).testBit i = (decide (i < k) && (value (2 ^ w) xs).testBit (k - 1 - i)) := by
  have reach := le_limbsFor hw k
  obtain ⟨v, l⟩ := shlMag_right hw hx (limbsFor w k * w - k)
  have nl := shlMag_normal hw hx nx (limbsFor w k * w - k)
  simp only [reverse, value_norm]
  generalize limbsFor w k = n at *
  rw [Nat.mul_comm] at reach
  -- it has room
  have fits : value (2 ^ w) (shlMag w xs (n * w - k)) < (2 ^ w) ^ n := by
    rw [v, Nat.shiftLeft_eq, split_pow (k := k) (by rw [Nat.mul_comm]; exact reach), Nat.mul_comm w n]
    exact Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos _)
  have short : (shlMag w xs (n * w - k)).length ≤ n := by
    apply Nat.le_of_not_lt
    intro more
    have some : shlMag w xs (n * w - k) ≠ [] := by intro e; simp [e] at more
    have := nl.le_value (β := 2 ^ w) some
    have : (2 ^ w) ^ n ≤ (2 ^ w) ^ ((shlMag w xs (n * w - k)).length - 1) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    omega
  generalize hup : shlMag w xs (n * w - k) ++ List.replicate (n - (shlMag w xs (n * w - k)).length) 0 = up
  have len : up.length = n := by rw [← hup]; simp; omega
  have lup : Limbs (2 ^ w) up := by rw [← hup]; exact Limbs.append.2 ⟨l, Limbs.zeros (Nat.two_pow_pos _) _⟩
  have vup : value (2 ^ w) up = value (2 ^ w) xs <<< (n * w - k) := by rw [← hup, value_append, value_zeros, Nat.mul_zero, Nat.add_zero, v]
  have lt' : Limbs (2 ^ w) (up.reverse.map (turned w)) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact turned_lt ..
  rw [testBit_value hw lt']
  have m := Nat.mod_lt i hw
  have d := Nat.div_add_mod i w
  have pos := Nat.zero_le (i / w)
  by_cases h : i / w < n
  · -- the limb as far from the top, and the bit in it
    have e : (up.reverse.map (turned w))[i / w]?.getD 0 = turned w (up[n - 1 - i / w]?.getD 0) := by
      have at_ : n - 1 - i / w < up.length := by omega
      rw [List.getElem?_map, List.getElem?_reverse (by omega), len, List.getElem?_eq_getElem at_]
      rfl
    have at_ : w * (n - 1 - i / w) + (w - 1 - i % w) = n * w - 1 - i := by
      have : w * (n - 1 - i / w) = w * n - w - w * (i / w) := by rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      have : w * (i / w + 1) ≤ w * n := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm n w]
      omega
    have q : (n * w - 1 - i) / w = n - 1 - i / w := by
      rw [← at_, Nat.mul_add_div hw, Nat.div_eq_of_lt (show w - 1 - i % w < w by omega), Nat.add_zero]
    have r : (n * w - 1 - i) % w = w - 1 - i % w := by
      rw [← at_, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e, testBit_turned, ← q, ← r, ← testBit_value hw lup, vup, Nat.testBit_shiftLeft]
    have inside : i < n * w := by
      have : w * (i / w + 1) ≤ w * n := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm]
      omega
    simp only [m, decide_true, Bool.true_and]
    by_cases b : i < k
    · rw [show n * w - 1 - i - (n * w - k) = k - 1 - i by omega]
      simp [b]; intro _; omega
    · simp [b]; intro _; omega
  · have none : (up.reverse.map (turned w))[i / w]? = none := by simp [len]; omega
    have : k ≤ i := by
      have : w * n ≤ w * (i / w) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm n w] at reach
      omega
    rw [none]
    simp; omega

/-- `count_ones` of a word, and of any number. -/
def ones (x : Nat) : Nat := if _h : x = 0 then 0 else x % 2 + ones (x / 2)

theorem ones_step (x : Nat) : ones x = x % 2 + ones (x / 2) := by
  by_cases h : x = 0
  · subst h; rw [ones]; simp
  · rw [ones]; simp [h]

theorem ones_append (n a b : Nat) (h : a < 2 ^ n) : ones (a + 2 ^ n * b) = ones a + ones b := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simpa using h
    subst this
    have : ones 0 = 0 := by rw [ones]; rfl
    simp [this]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [ones_step, ones_step a, Nat.pow_succ, show a + 2 ^ n * 2 * b = a + 2 * (2 ^ n * b) by grind, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide), ih _ (by omega)]
    omega

/-- `count_ones`. -/
def countOnes (xs : List Nat) : Nat := (xs.map ones).sum

theorem countOnes_right {w : Nat} {xs : List Nat} (hx : Limbs (2 ^ w) xs) : countOnes xs = ones (value (2 ^ w) xs) := by
  induction xs with
  | nil => rw [ones]; rfl
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    rw [value, ones_append w x _ lx, ← ih lxs]
    rfl

/-- `bits_at`: the bits of one limb, and those of the next one above them. -/
def bitsAt (w : Nat) (xs : List Nat) (i k : Nat) : Nat :=
  ((xs[i / w]?.getD 0) >>> (i % w) ||| if i % w = 0 then 0 else (xs[i / w + 1]?.getD 0) <<< (w - i % w) % 2 ^ w) % 2 ^ k

theorem bitsAt_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (i : Nat) {k : Nat} (hk : k ≤ w) :
    bitsAt w xs i k = value (2 ^ w) xs >>> i % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  have m := Nat.mod_lt i hw
  have d := Nat.div_add_mod i w
  simp only [bitsAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or]
  by_cases h : j < k
  · simp only [h, decide_true, Bool.true_and, testBit_value hw hx]
    have high {x : Nat} {y : Nat} (hy : w ≤ y) (hx : x < 2 ^ w) : x.testBit y = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hy))
    have lt (n : Nat) : xs[n]?.getD 0 < 2 ^ w := by
      cases e : xs[n]? with
      | none => exact Nat.two_pow_pos _
      | some x => exact hx x (List.mem_of_getElem? e)
    by_cases c : i % w + j < w
    · -- in the first limb
      have q : (i + j) / w = i / w := by
        rw [show i + j = w * (i / w) + (i % w + j) by omega, Nat.mul_add_div hw, Nat.div_eq_of_lt c, Nat.add_zero]
      have r : (i + j) % w = i % w + j := by
        rw [show i + j = w * (i / w) + (i % w + j) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt c]
      rw [q, r]
      split
      · simp
      · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        simp; omega
    · -- in the next one
      have q : (i + j) / w = i / w + 1 := by
        rw [show i + j = w * (i / w + 1) + (i % w + j - w) by rw [Nat.mul_succ]; omega, Nat.mul_add_div hw, Nat.div_eq_of_lt (show i % w + j - w < w by omega), Nat.add_zero]
      have r : (i + j) % w = i % w + j - w := by
        rw [show i + j = w * (i / w + 1) + (i % w + j - w) by rw [Nat.mul_succ]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (show i % w + j - w < w by omega)]
      rw [q, r, high (by omega) (lt _), Bool.false_or]
      simp only [show i % w ≠ 0 by omega, ite_false]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, show j - (w - i % w) = i % w + j - w by omega]
      simp [show j < w by omega]; intro _; omega
  · simp [h]

/-- `digits_by_bits`, for a number of `len` bits. -/
def digitsByBits (w : Nat) (xs : List Nat) (len k : Nat) : List Nat := (List.range (max (limbsFor k len) 1)).reverse.map fun i => bitsAt w xs (k * i) k

/-- `trailing_zeros` finds the lowest bit. -/
theorem twos_lowest {w : Nat} {xs : List Nat} (hx : Limbs (2 ^ w) xs) (h : 0 < value (2 ^ w) xs) :
    (value (2 ^ w) xs).testBit (twos w xs) = true ∧ ∀ i < twos w xs, (value (2 ^ w) xs).testBit i = false := by
  obtain ⟨y, e, odd⟩ := twos_right hx h
  rw [e]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Nat.testBit_two_pow_mul, Nat.sub_self, Nat.testBit_zero]
    simp [odd]
  · rw [Nat.testBit_two_pow_mul]
    simp; omega

end BigNumbers

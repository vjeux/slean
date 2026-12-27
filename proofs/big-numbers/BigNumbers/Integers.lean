import BigNumbers.Vectors
import BigNumbers.Library

/-!
# `Int`'s shifts, and digits

What Lean defines on `Int` by its two constructors is here by the sign and the magnitude, and digits for a base that's a power of two are bits.

| here | in the code | as read |
|---|---|---|
| `intShl` | `engines/slean-rt/src/bits.rs` `int_shift_left` | `31f236f8` |
| `intShr` | `engines/slean-rt/src/bits.rs` `int_shift_right` | `024f03ba` |
| one more | `engines/slean-rt/src/bits.rs` `up_by_one` | `78bc210e` |
| `intNot` | `engines/slean-rt/src/bits.rs` `int_not` | `718ec997` |
| `intSign` | `engines/slean-rt/src/bits.rs` `int_sign` | `0c4f860e` |
| `intZeros` | `engines/slean-rt/src/bits.rs` `int_trailing_zeros` | `e7acf193` |
| `toDigits` | `engines/slean-rt/src/bits.rs` `to_digits` | `d8ef2fdb` |
| `Nat.digitChar` | `engines/slean-rt/src/bits.rs` `digit` | `70961c80` |
| `nextPowerOfTwo` | `engines/slean-rt/src/bits.rs` `next_power_of_two` | `b86f5dbf` |
-/

namespace BigNumbers

/-! ## Integers -/

theorem signed_cases (i : Int) : ∃ b m, i = signed b m ∧ (b = true → 0 < m) := by
  match i with
  | .ofNat m => exact ⟨false, m, rfl, by simp⟩
  | .negSucc m => exact ⟨true, m + 1, rfl, by omega⟩

/-- `int_shift_left`. -/
def intShl (b : Bool) (m s : Nat) : Int := signed b (value (2 ^ 64) (shlMag 64 (limbs m) s))

/-- **`Int.shiftLeft`.** -/
theorem int_shift_left_right (b : Bool) (m s : Nat) : Int.shiftLeft (signed b m) s = intShl b m s := by
  obtain ⟨v, l, _⟩ := limbs_right m
  rw [intShl, (shlMag_right (by decide) l s).1, v]
  cases b
  · rfl
  · match m with
    | 0 => simp [signed, Int.shiftLeft]
    | m + 1 =>
      show Int.negSucc (((m + 1) <<< s) - 1) = -(((m + 1) <<< s : Nat) : Int)
      have : 0 < (m + 1) <<< s := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos s)
      omega

/-- `int_shift_right`: below zero one more where a bit is lost. -/
def intShr (b : Bool) (m s : Nat) : Int :=
  let up := b && m ≠ 0 && twos 64 (limbs m) < s
  signed b (value (2 ^ 64) (shrMag 64 (limbs m) s) + up.toNat)

/-- **`Int.shiftRight`.** -/
theorem int_shift_right_right (b : Bool) (m s : Nat) : Int.shiftRight (signed b m) s = intShr b m s := by
  obtain ⟨v, l, _⟩ := limbs_right m
  simp only [intShr]
  rw [(shrMag_right (by decide) l s).1, v]
  cases b
  · simp [signed]; rfl
  · match m with
    | 0 => simp [signed, Int.shiftRight]
    | m + 1 =>
      show Int.negSucc (m >>> s) = _
      obtain ⟨y, e, odd⟩ := twos_right l (by rw [v]; omega)
      rw [v] at e
      generalize twos 64 (limbs (m + 1)) = t at *
      have p := Nat.two_pow_pos s
      have d1 := Nat.div_add_mod m (2 ^ s)
      have d2 := Nat.div_add_mod (m + 1) (2 ^ s)
      have l1 := Nat.mod_lt m p
      have l2 := Nat.mod_lt (m + 1) p
      -- a bit is lost where two doesn't divide it so often
      have lost : (m + 1) % 2 ^ s = 0 ↔ s ≤ t := by
        constructor
        · intro z
          apply Nat.le_of_not_lt
          intro lt
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero z
          rw [e, show 2 ^ s = 2 ^ t * (2 * 2 ^ (s - t - 1)) by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega, Nat.mul_assoc] at hq
          have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) hq
          rw [this, Nat.mul_assoc, Nat.mul_mod_right] at odd
          cases odd
        · intro le
          rw [e, show 2 ^ t = 2 ^ s * 2 ^ (t - s) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc, Nat.mul_mod_right]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      by_cases c : t < s
      · have : (m + 1) / 2 ^ s = m / 2 ^ s := by
          have nz : (m + 1) % 2 ^ s ≠ 0 := fun h => by have := lost.1 h; omega
          rw [Nat.succ_div]
          split
          · rename_i h; exact absurd (Nat.mod_eq_zero_of_dvd h) nz
          · rfl
        rw [show (true && decide (m + 1 ≠ 0) && decide (t < s)) = true by simp [c], this]
        rfl
      · have : (m + 1) / 2 ^ s = m / 2 ^ s + 1 := by
          rw [Nat.succ_div]
          split
          · rfl
          · rename_i h; exact absurd (Nat.dvd_of_mod_eq_zero (lost.2 (by omega))) h
        rw [show (true && decide (m + 1 ≠ 0) && decide (t < s)) = false by simp [c], this]
        rfl

/-- `int_not`. -/
def intNot (b : Bool) (m : Nat) : Int := if b then (m - 1 : Nat) else -((m + 1 : Nat) : Int)

/-- **`Int.not`,** of an integer whose 0 has no sign. -/
theorem int_not_right (b : Bool) (m : Nat) (h : b = true → 0 < m) : Int.not (signed b m) = intNot b m := by
  cases b
  · show Int.negSucc m = _
    simp [intNot]; omega
  · match m, h rfl with
    | m + 1, _ => show Int.ofNat m = _; simp [intNot]

/-- `int_sign`. -/
def intSign (b : Bool) (m : Nat) : Int := if m = 0 then 0 else if b then -1 else 1

/-- **`Int.sign`.** -/
theorem int_sign_right (b : Bool) (m : Nat) : Int.sign (signed b m) = intSign b m := by
  cases b <;> match m with
    | 0 => rfl
    | m + 1 => rfl

/-- `int_trailing_zeros`. -/
def intZeros (m : Nat) : Nat := if m = 0 then 0 else twos 64 (limbs m)

/-- **`Int.trailingZeros`.** -/
theorem int_zeros_right (b : Bool) (m : Nat) : Int.trailingZeros (signed b m) = intZeros m := by
  rw [intZeros]
  split
  · subst_vars; cases b <;> rfl
  · rename_i z
    obtain ⟨v, l, nm⟩ := limbs_right m
    obtain ⟨y, e, odd⟩ := twos_right l (by rw [v]; omega)
    rw [v] at e
    generalize twos 64 (limbs m) = t at *
    subst e
    clear z v l nm
    have odd : signed b y % 2 = 1 := by cases b <;> simp only [signed] <;> omega
    have some : signed b y ≠ 0 := by intro e; rw [e] at odd; cases odd
    have e : signed b (2 ^ t * y) = 2 ^ t * signed b y := by
      cases b
      · simp [signed]
      · simp only [signed, ite_true, Int.mul_neg]; push_cast; rfl
    rw [e]
    generalize signed b y = i at *
    clear e
    induction t with
    | zero => rw [Int.pow_zero, Int.one_mul]; exact Int.trailingZeros_eq_zero_of_mod_eq odd
    | succ t ih =>
      rw [Int.pow_succ, Int.mul_comm (2 ^ t) 2, Int.mul_assoc, Int.trailingZeros_two_mul, ih]
      have := Int.pow_pos (n := 2) (m := t) (by decide)
      exact Int.mul_ne_zero (by omega) some

/-! ## Digits -/

/-- **Digits for a base that's a power of two are bits.** -/
theorem digits_by_bits {k : Nat} (hk : 0 < k) (le : k ≤ 64) (n : Nat) :
    Nat.toDigits (2 ^ k) n = (digitsByBits 64 (limbs n) (bits n) k).map Nat.digitChar := by
  obtain ⟨v, l, nn⟩ := limbs_right n
  have b1 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  -- as the bits of the number itself
  have same : digitsByBits 64 (limbs n) (bits n) k = (List.range (max (limbsFor k (bits n)) 1)).reverse.map fun i => n >>> (k * i) % 2 ^ k := by
    rw [digitsByBits]
    apply List.map_congr_left
    intro i _
    rw [bitsAt_right (by decide) l _ le, v]
  rw [same]
  clear same v l nn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 2 ^ k
    · have : limbsFor k (bits n) ≤ 1 := by
        have := bits_le.2 h
        rw [limbsFor]
        apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hk]
        omega
      rw [Nat.toDigits_of_lt_base h, Nat.max_eq_right this]
      simp [Nat.mod_eq_of_lt h]
    · have q : n / 2 ^ k < n := Nat.div_lt_self (by omega) b1
      have more : 2 ^ k ≤ n := by omega
      have count : max (limbsFor k (bits n)) 1 = max (limbsFor k (bits (n / 2 ^ k))) 1 + 1 := by
        have z : n / 2 ^ k ≠ 0 := by
          have := Nat.div_pos more (Nat.two_pow_pos k)
          omega
        have e : bits n = bits (n / 2 ^ k) + k := by
          have move (w : Nat) : bits n ≤ w + k ↔ bits (n / 2 ^ k) ≤ w := by
            rw [bits_le, bits_le, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.pow_add]
          have h1 := (move (bits (n / 2 ^ k))).2 (Nat.le_refl _)
          have h2 : ¬ bits n ≤ k := fun h => by have := bits_le.1 h; omega
          have h3 := (move (bits n - k)).1 (by omega)
          omega
        have : 0 < bits (n / 2 ^ k) := by simp [bits, z]
        rw [e, limbsFor, limbsFor, show bits (n / 2 ^ k) + k + (k - 1) = bits (n / 2 ^ k) + (k - 1) + k by omega, Nat.add_div_right _ hk]
        have : 1 ≤ (bits (n / 2 ^ k) + (k - 1)) / k := (Nat.le_div_iff_mul_le hk).2 (by omega)
        omega
      rw [Nat.toDigits_of_base_le b1 more, ih _ q, count, List.range_succ_eq_map]
      simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add, Nat.mul_comm]

/-- `to_digits`. -/
def toDigits (b n : Nat) : Option (List Char) :=
  let byBits (k : Nat) := (digitsByBits 64 (limbs n) (bits n) k).map Nat.digitChar
  match b with
  | 2 => some (byBits 1)
  | 4 => some (byBits 2)
  | 8 => some (byBits 3)
  | 10 => some (Nat.repr n).toList
  | 16 => some (byBits 4)
  | _ => none

/-- **`Nat.toDigits`.** -/
theorem to_digits_right (b n : Nat) (ds : List Char) (h : toDigits b n = some ds) : Nat.toDigits b n = ds := by
  unfold toDigits at h
  simp only at h
  split at h
  · cases h; exact digits_by_bits (k := 1) (by decide) (by decide) n
  · cases h; exact digits_by_bits (k := 2) (by decide) (by decide) n
  · cases h; exact digits_by_bits (k := 3) (by decide) (by decide) n
  · cases h; simp [Nat.repr]
  · cases h; exact digits_by_bits (k := 4) (by decide) (by decide) n
  · cases h

/-! ## The next power of two -/

/-- `next_power_of_two`: the number itself, or 1 above its bits. -/
def nextPowerOfTwo (n : Nat) : Nat := if (log2Exact 64 (limbs n)).isSome then n else 1 <<< bits n

/-- **`log2_exact` finds every power of two.** -/
theorem log2Exact_all {w : Nat} {xs : List Nat} (hx : Held (2 ^ w) xs) {k : Nat} (h : value (2 ^ w) xs = 2 ^ k) : (log2Exact w xs).isSome := by
  obtain ⟨lx, nx⟩ := hx
  rcases List.eq_nil_or_concat xs with rfl | ⟨low, top, rfl⟩
  · simp only [value] at h
    have := Nat.two_pow_pos k
    omega
  · rw [List.concat_eq_append] at *
    obtain ⟨ll, lt⟩ := Limbs.append.1 lx
    have lt := (Limbs.cons.1 lt).1
    have t0 : 0 < top := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [Normal, z] at nx
    rw [value_append, value, value, Nat.mul_zero, Nat.add_zero, ← Nat.pow_mul] at h
    have small := value_lt ll
    rw [← Nat.pow_mul] at small
    -- the power of two reaches past the lower limbs, so they're a multiple of what they are less than
    have le : w * low.length ≤ k := by
      apply Nat.le_of_not_lt
      intro l
      have : 2 ^ k < 2 ^ (w * low.length) := Nat.pow_lt_pow_right (by decide) l
      have : 2 ^ (w * low.length) * 1 ≤ 2 ^ (w * low.length) * top := Nat.mul_le_mul_left _ t0
      omega
    rw [show 2 ^ k = 2 ^ (w * low.length) * 2 ^ (k - w * low.length) by rw [← Nat.pow_add]; congr 1; omega] at h
    have zero : value (2 ^ w) low = 0 := by
      have := congrArg (· % 2 ^ (w * low.length)) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] using this
    rw [zero, Nat.zero_add] at h
    have power := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
    obtain ⟨y, e, odd⟩ := trailing_right t0 lt
    have one : 2 ^ trailing w top = top := by
      have d : y ∣ 2 ^ (k - w * low.length) := ⟨2 ^ trailing w top, by rw [← power, Nat.mul_comm]; exact e⟩
      have c : Nat.Coprime y (2 ^ (k - w * low.length)) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, odd]
        rfl
      rw [Nat.Coprime.eq_one_of_dvd c d, Nat.mul_one] at e
      exact e.symm
    have zeros : low.all (· == 0) := by
      clear h small le ll nx lx power
      induction low with
      | nil => rfl
      | cons x xs ih =>
        rw [value] at zero
        have : 2 ^ w * value (2 ^ w) xs = 0 := by omega
        have := (Nat.mul_eq_zero.1 this).resolve_left (by have := Nat.two_pow_pos w; omega)
        simp only [List.all_cons, ih this, show x = 0 by omega]
        rfl
    simp only [log2Exact, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    rw [ite_eq_left ⟨one, zeros⟩]
    rfl

/-- The loop of Lean's own definition, which has a private name. -/
def goName : Lean.Name := (((Lean.Name.mkNum `_private.Init.Data.Nat.Power2.Basic 0).str "Nat").str "nextPowerOfTwo").str "go"
local macro "next_go" : term => return Lean.mkCIdent goName
local macro "unfold_go" : tactic => let go := Lean.mkCIdent goName; `(tactic| rw [$go:ident])

/-- What it looks for by doubling: the first one, from `2^i` on, that isn't below the number. -/
theorem nextPowerOfTwo_go {n j : Nat} (up : n ≤ 2 ^ j) (i : Nat) (h : 2 ^ i > 0) (le : i ≤ j) (first : ∀ k < j, i ≤ k → 2 ^ k < n) :
    next_go n (2 ^ i) h = 2 ^ j := by
  unfold_go
  by_cases e : i = j
  · subst e
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (first i (by omega) (Nat.le_refl _))]
    simp only [← Nat.pow_succ]
    exact nextPowerOfTwo_go up (i + 1) _ (by omega) (fun k hk h => first k hk (by omega))
termination_by j - i

/-- **`Nat.nextPowerOfTwo`.** -/
theorem next_power_of_two_right (n : Nat) : Nat.nextPowerOfTwo n = nextPowerOfTwo n := by
  obtain ⟨v, l, _⟩ := limbs_right n
  have right {j : Nat} (up : n ≤ 2 ^ j) (first : ∀ k < j, 2 ^ k < n) : Nat.nextPowerOfTwo n = 2 ^ j :=
    nextPowerOfTwo_go up 0 (by decide) (Nat.zero_le _) (fun k hk _ => first k hk)
  rw [nextPowerOfTwo]
  cases h : log2Exact 64 (limbs n) with
  | some k =>
    have e := log2Exact_right h
    rw [v] at e
    simp only [Option.isSome_some, ite_true]
    rw [right (j := k) (by omega) (fun i hi => by rw [e]; exact Nat.pow_lt_pow_right (by decide) hi), e]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.shiftLeft_eq, Nat.one_mul]
    apply right (Nat.le_of_lt (lt_bits n))
    intro k hk
    have : ¬ bits n ≤ k := by omega
    rw [bits_le] at this
    have : n ≠ 2 ^ k := fun e => by
      have := log2Exact_all (k := k) (limbs_right n).2 (by rw [v, e])
      rw [h] at this
      cases this
    omega

end BigNumbers

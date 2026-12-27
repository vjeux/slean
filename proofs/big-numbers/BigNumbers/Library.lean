import BigNumbers.Signs
import BigNumbers.Decimal
import BigNumbers.Root
import Std.Data.String.ToNat

/-!
# Functions that Lean defines in Lean

Official Lean compiles `Nat.testBit`, `Nat.repr` or `String.toNat?` as they are written: a shift of the whole number for one bit, a division of it for
each digit. Here compiled code calls a function of the runtime in the place of such a definition where a number is an object, and the theorem that
allows it is about the definition itself: `X_right` says that the runtime's `x` gives what Lean's `X` gives, for all arguments. Where the runtime's
has no answer (`none`, a null pointer), Lean's own code runs.

| here | in the code | as read |
|---|---|---|
| `testBit` | `engines/slean-rt/src/nat.rs` `test_bit` | `a88ab985` |
| `sqrt` | `engines/slean-rt/src/nat.rs` `sqrt` | `d2d05620` |
| `repr` | `engines/slean-rt/src/nat.rs` `repr` | `eaaeafc9` |
| `digitsOf` | `engines/slean-rt/src/nat.rs` `digits_of` | `3873381c` |
| `strToNat` | `engines/slean-rt/src/nat.rs` `str_to_nat` | `f040fac2` |
| `sliceToNat` | `engines/slean-rt/src/nat.rs` `slice_to_nat` | `ca29a2a7` |
| `sliceToNat?` | `engines/slean-rt/src/nat.rs` `slice_to_nat_opt` | `e50c35c1` |
-/

namespace BigNumbers

/-- `test_bit`. -/
def testBit (m n : Nat) : Bool := bit 64 (limbsOf (2 ^ 64) m) n

/-- **`Nat.testBit`.** -/
theorem test_bit_right (m n : Nat) : testBit m n = Nat.testBit m n := by
  obtain ⟨v, s, _⟩ := limbsOf_right (β := 2 ^ 64) (by decide) m
  rw [testBit, bit_right (by decide) s, v]

/-- `sqrt`. -/
def sqrt (n : Nat) : Nat := sqrtMag 64 (size (2 ^ 64) n) (if n = 0 then 0 else n.log2 + 1) n

/-- **`Nat.sqrt`.** -/
theorem sqrt_right (n : Nat) : sqrt n = Nat.sqrt n := by
  by_cases z : n = 0
  · subst z
    have : size (2 ^ 64) 0 = 0 := by rw [size]; simp
    rw [sqrt, this, sqrtMag]
    rfl
  · simp only [sqrt, z, ite_false]
    have low := Nat.log2_self_le z
    apply sqrtMag_right (by decide) (by simpa using low) Nat.lt_log2_self (by omega)
    have h := lt_size (β := 2 ^ 64) (by decide) n
    rw [← Nat.pow_mul] at h
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt low h)

/-! ## Printing -/

/-- Up to 32 limbs a number is printed 19 digits at a time. -/
def isShort (n : Nat) : Bool := size (2 ^ 64) n ≤ 32

/-- `repr`: none for a number that a word holds. -/
def repr (n : Nat) : Option String :=
  let len := size (2 ^ 64) n
  if len ≤ 1 then none else some (toDecimal isShort (powers (2 ^ 64) len len 0) n)

theorem reprFast_big {n : Nat} (h : 2 ^ 64 ≤ n) : Nat.reprFast n = Nat.repr n := by
  have a : ¬ n < USize.size := by
    have := USize.size_le
    omega
  unfold Nat.reprFast
  simp only [a, dite_false]
  split
  · rename_i lt
    have : n < 128 := Nat.lt_of_lt_of_le lt (Nat.le_of_eq (by rfl))
    omega
  · rfl

/-- **`Nat.reprFast`,** which runs for `Nat.repr` and `toString`. -/
theorem repr_right (n : Nat) (s : String) (h : repr n = some s) : s = Nat.reprFast n := by
  simp only [repr] at h
  split at h
  · cases h
  · rename_i more
    cases h
    have big : 2 ^ 64 ≤ n := by
      have := size_le (β := 2 ^ 64) (by decide) (n := n) (Nat.pos_of_ne_zero (by intro e; subst e; simp [size] at more))
      have : (2 ^ 64) ^ 1 ≤ (2 ^ 64) ^ (size (2 ^ 64) n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [reprFast_big big]
    exact toDecimal_right _ (powers_right (by decide) (by decide) _ _ (Nat.le_refl _))

/-! ## Reading -/

/-- How many digits `read` gives to the low part: none of at most `19·32`; else as many as the longest `19·2^k` of the powers that are there, up to
`n / 2`. -/
def lowDigits (n : Nat) : Option Nat := if n ≤ 19 * 32 then none else some (19 * 2 ^ ((n - 1) / 19).log2)

/-- `slice_to_nat`. -/
def sliceToNat (s : String.Slice) : Option Nat := strToNat lowDigits s.copy.toList

/-- `slice_to_nat_opt`. -/
def sliceToNat? (s : String.Slice) : Option Nat := sliceToNat s

theorem isNat_loop (cs : List Char) (last : Bool) :
    (do
      let __s ← forIn cs (none, last) fun c (__s : Option Bool × Bool) =>
        if c = '_' then if (!__s.snd) = true then pure (ForInStep.done (some false, __s.snd)) else pure (ForInStep.yield (none, false))
        else if c.isDigit = true then pure (ForInStep.yield (none, true)) else pure (ForInStep.done (some false, __s.snd))
      match __s.fst with
      | some r => pure r
      | none => pure __s.snd : Id Bool).run = (digitsOf last cs).isSome := by
  induction cs generalizing last with
  | nil => cases last <;> rfl
  | cons c cs ih =>
    simp only [List.forIn_cons, digitsOf]
    by_cases h : c = '_'
    · subst h
      cases last
      · rfl
      · simpa using ih false
    · by_cases d : c.isDigit
      · simpa [h, d] using ih true
      · simp [h, d]

theorem isNat_right (s : String.Slice) : s.isNat = (digitsOf false s.copy.toList).isSome := by
  unfold String.Slice.isNat
  simp only [String.Slice.forIn_eq_forIn_toList]
  refine Eq.trans ?_ (isNat_loop s.copy.toList false)
  congr 2
  funext r
  rcases r with ⟨_ | _, _⟩ <;> rfl

theorem digitsOf_filter {last : Bool} {cs ds : List Char} (h : digitsOf last cs = some ds) : ds = cs.filter (· != '_') := by
  induction cs generalizing last ds with
  | nil => cases last <;> simp_all [digitsOf]
  | cons c cs ih =>
    rw [digitsOf] at h
    split at h
    · rename_i e
      split at h
      · simpa [e] using ih h
      · cases h
    · rename_i e
      split at h
      · obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 h
        simp [e, ih he]
      · cases h

/-- **`String.Slice.toNat?`,** which `String.toNat?` is of the whole string. -/
theorem slice_to_nat_opt_right (s : String.Slice) : sliceToNat? s = s.toNat? := by
  rw [sliceToNat?, sliceToNat, strToNat]
  cases h : digitsOf false s.copy.toList with
  | none =>
    rw [String.Slice.toNat?_eq_none (by rw [isNat_right, h]; rfl)]
    rfl
  | some ds =>
    rw [String.Slice.toNat?_eq_some_ofDigitChars (by rw [isNat_right, h]; rfl), ← digitsOf_filter h]
    simp [read_right]

/-- **`String.Slice.toNat!`,** where there's a number. -/
theorem slice_to_nat_right (s : String.Slice) (n : Nat) (h : sliceToNat s = some n) : n = s.toNat! := by
  rw [← sliceToNat?, slice_to_nat_opt_right] at h
  have is := String.Slice.isNat_of_toNat?_eq_some h
  rw [String.Slice.toNat?, is, ite_eq_left rfl, Option.some.injEq] at h
  rw [String.Slice.toNat!, is, ite_eq_left rfl, h]

end BigNumbers

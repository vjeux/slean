import BigNumbers.Gcd

/-!
# Powers, and division by a power of two

`pow_mag` takes the twos out (for one square only whole limbs of zeros), squares what's odd from the top bit of the exponent on, and gives the twos back as
a shift; the square of a number with a lowest limb that isn't 0 is a product alone. A division by a power of two
is a shift to the right, and its remainder the bits below; and a product by one a shift to the left. So for the runtime, and for `Natural`, with which the
kernel and `Meta` compute: a table that's a number read by `x / 2 ^ (w * i) % 2 ^ w` asks for a shift and the `w` bits below, where it was two divisions. `mul_mag` is taken here for the product.

| here | in the code | as read |
|---|---|---|
| `powMag` | `engines/slean-base/src/mag.rs` `pow_mag_into` | `26263f77` |
| `square_right`; else `powMag` | `engines/slean-base/src/mag.rs` `pow_mag` | `7cee67c9` |
| `pow_room_right`, `pow_room_products` | `engines/slean-base/src/mag.rs` `pow_room` | `9218acfd` |
| `log2Exact` | `engines/slean-base/src/mag.rs` `log2_exact` | `19c5a6b9` |
| `powMag` (before it, Lean before 4.35 ends for any exponent past 2^32 - 1, for 0 and 1 too) | `engines/slean-rt/src/nat.rs` `pow` | `9e5117ac` |
| the magnitudes' `PowersModulo.pow_mod_right` (`proofs/PowersModulo.lean`), written where it's wanted; by 0 or an object around it `powMag`; below zero, `m` less that for an odd exponent, as `mpz_powm` | `engines/slean-rt/src/nat.rs` `powmod` | `7f21644d` |
| two words or 128 bits: `WideInts.right_nat`; below zero: `tdiv_right`, `by_zero`; `cmpMag`, `quotient_below`; `shr_div`; else a quotient | `engines/slean-rt/src/nat.rs` `big_div` | `7c47b0ba` |
| `cmpMag`, `quotient_below`; 128 bits: `WideInts.wide_right`; `shr_div`, `lowMag` (`Bits`); else a quotient and a remainder | `engines/slean-base/src/number.rs` `Natural::div_rem` | `0aadd549` |
| `lowMag` (`Bits`) | `engines/slean-base/src/number.rs` `Natural::below` | `eda89974` |
| 128 bits: `WideInts.wide_right`; else `divMag` (`ByTwo`) | `engines/slean-base/src/number.rs` `Natural::quotient` | `f2ef9f85` |
| `low_limb_mod`; 128 bits: `WideInts.wide_right`; `byLimb_digits` (`ByOne`); else `divMag` (`ByTwo`) | `engines/slean-base/src/number.rs` `Natural::rest` | `933c68dc` |
| two words: `WideInts.words_product`; `shl_mul`; else a product | `engines/slean-base/src/number.rs` `Natural::product` | `0e3d06d6` |
| `Natural::product` | `engines/slean-base/src/number.rs` `Natural::times` | `9c4afc45` |
| two words or 128 bits: `WideInts.right_nat`; by 0 the number itself; below zero: `tdiv_right`; `cmpMag`, `quotient_below`; `lowMag` (`Bits`); else a remainder | `engines/slean-rt/src/nat.rs` `big_mod` | `c8f89a39` |
-/

namespace BigNumbers

/-- `pow_mag_into`'s loop, from the bit `i - 1` of `e` down: a square, and once more the number where the bit is 1. -/
def powLoop (x e : Nat) : (i : Nat) → (r : Nat) → Nat
  | 0, r => r
  | i + 1, r => powLoop x e i (if (e >>> i) % 2 = 1 then r * r * x else r * r)

theorem powLoop_right (x e i : Nat) : powLoop x e i (x ^ (e >>> i)) = x ^ e := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [powLoop, ← ih]
    congr 1
    have h : e >>> (i + 1) = (e >>> i) / 2 := by rw [Nat.shiftRight_succ]
    rw [h]
    generalize e >>> i = n
    have sq : x ^ (n / 2) * x ^ (n / 2) = x ^ (2 * (n / 2)) := by rw [← Nat.pow_add]; congr 1; omega
    split
    · rw [sq, ← Nat.pow_succ]; congr 1; omega
    · rw [sq]; congr 1; omega

/-- `pow_mag_into`'s first loop, the same step in words that hold numbers below `lim`: up to the first one that they don't. (The square and the
number that it's multiplied by are asked one after the other; for one that isn't 0 that's the same.) -/
def powWords (lim x e : Nat) : (i : Nat) → (r : Nat) → Nat × Nat
  | 0, r => (0, r)
  | i + 1, r => if r * r < lim ∧ r * r * (if (e >>> i) % 2 = 1 then x else 1) < lim then powWords lim x e i (r * r * (if (e >>> i) % 2 = 1 then x else 1)) else (i + 1, r)

/-- Where it stops, the other loop goes on. -/
theorem powWords_right (lim x e i r : Nat) : powLoop x e (powWords lim x e i r).1 (powWords lim x e i r).2 = powLoop x e i r := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    rw [powWords, powLoop]
    have step : (if (e >>> i) % 2 = 1 then r * r * x else r * r) = r * r * (if (e >>> i) % 2 = 1 then x else 1) := by split <;> simp
    rw [step]
    generalize r * r * (if (e >>> i) % 2 = 1 then x else 1) = q at *
    by_cases c : r * r < lim ∧ q < lim
    · rw [ite_eq_left c, ih]
    · rw [ite_eq_right c]
      show powLoop x e (i + 1) r = _
      rw [powLoop, step]

/-- The twos that `pow_mag_into` takes out: all of them, and for a square whole limbs of zeros alone. -/
def takenOut (w : Nat) (xs : List Nat) (e : Nat) : Nat := if e = 2 then twos w xs / w * w else twos w xs

/-- `pow_mag_into`. (What's left of the number is there already where no bit of a limb moves, and the last product goes to its place at once where no
twos come back.) -/
def powMag (w : Nat) (xs : List Nat) (e : Nat) : Nat :=
  if xs = [] ∨ e = 0 then (if e = 0 then 1 else 0) else
  let odd := value (2 ^ w) (shrMag w xs (takenOut w xs e))
  let first := if (shrMag w xs (takenOut w xs e)).length = 1 then powWords (2 ^ (2 * w)) odd e e.log2 odd else (e.log2, odd)
  (if odd = 1 then 1 else powLoop odd e first.1 first.2) <<< (takenOut w xs e * e)

/-- **`pow_mag` is `^`.** -/
theorem powMag_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (nx : Normal xs) (e : Nat) :
    powMag w xs e = value (2 ^ w) xs ^ e := by
  rw [powMag]
  split
  · rename_i h
    split
    · rename_i z; simp [z]
    · rename_i z
      have : xs = [] := by simpa [z] using h
      subst this
      simp [value, Nat.zero_pow (Nat.pos_of_ne_zero z)]
  · rename_i h
    have hx0 : xs ≠ [] := fun e => h (.inl e)
    have he : e ≠ 0 := fun e => h (.inr e)
    have pos : 0 < value (2 ^ w) xs := by
      have := nx.le_value (β := 2 ^ w) hx0
      have : 0 < (2 ^ w) ^ (xs.length - 1) := Nat.pow_pos (Nat.two_pow_pos _)
      omega
    obtain ⟨y, ey⟩ : ∃ y, value (2 ^ w) xs = 2 ^ takenOut w xs e * y := by
      obtain ⟨y, ey, _⟩ := twos_right hx pos
      have le : takenOut w xs e ≤ twos w xs := by
        rw [takenOut]; split
        · exact Nat.div_mul_le_self _ _
        · exact Nat.le_refl _
      refine ⟨2 ^ (twos w xs - takenOut w xs e) * y, ?_⟩
      rw [ey, ← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have odd : value (2 ^ w) (shrMag w xs (takenOut w xs e)) = y := by
      rw [(shrMag_right hw hx _).1, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos _) ey
    simp only [odd]
    have words : (let first := if (shrMag w xs (takenOut w xs e)).length = 1 then powWords (2 ^ (2 * w)) y e e.log2 y else (e.log2, y)
        if y = 1 then 1 else powLoop y e first.1 first.2) = if y = 1 then 1 else powLoop y e e.log2 y := by
      by_cases c : (shrMag w xs (takenOut w xs e)).length = 1
      · simp only [c, ite_true, powWords_right]
      · simp only [c, ite_false]
    rw [words]
    generalize takenOut w xs e = i at *
    have loop : (if y = 1 then 1 else powLoop y e e.log2 y) = y ^ e := by
      split
      · rename_i one; simp [one]
      · have top : e >>> e.log2 = 1 := by
          rw [Nat.shiftRight_eq_div_pow]
          have h1 := Nat.log2_self_le he
          have h2 := Nat.lt_log2_self (n := e)
          rw [Nat.pow_succ] at h2
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        have := powLoop_right y e e.log2
        rwa [top, Nat.pow_one] at this
    rw [loop, Nat.shiftLeft_eq, ey, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm]

/-- `log2_exact`: `k` where the limbs are `2^k`. -/
def log2Exact (w : Nat) (xs : List Nat) : Option Nat :=
  match xs.getLast? with
  | none => none
  | some top => if 2 ^ trailing w top = top ∧ xs.dropLast.all (· == 0) then some (w * xs.dropLast.length + trailing w top) else none

/-- **`log2_exact` finds the exponent of a power of two.** -/
theorem log2Exact_right {w : Nat} {xs : List Nat} {k : Nat} (h : log2Exact w xs = some k) : value (2 ^ w) xs = 2 ^ k := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨low, top, rfl⟩
  · simp [log2Exact] at h
  · rw [List.concat_eq_append] at h ⊢
    simp only [log2Exact, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat] at h
    split at h
    · rename_i is
      obtain ⟨p, z⟩ := is
      cases h
      have z : low = List.replicate low.length 0 := by
        apply List.eq_replicate_iff.2
        refine ⟨rfl, fun x hx => ?_⟩
        simpa using List.all_eq_true.1 z x hx
      have v : value (2 ^ w) low = 0 := by rw [z, value_zeros]
      rw [value_append, v, value, value, Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← Nat.pow_mul, Nat.pow_add, p]
    · cases h

/-- **A quotient by a power of two is a shift.** -/
theorem shr_div {w : Nat} (hw : 0 < w) {xs ys : List Nat} (hx : Limbs (2 ^ w) xs) {k : Nat} (h : log2Exact w ys = some k) :
    value (2 ^ w) (shrMag w xs k) = value (2 ^ w) xs / value (2 ^ w) ys := by
  rw [(shrMag_right hw hx k).1, log2Exact_right h, Nat.shiftRight_eq_div_pow]

/-- **A remainder by a power of two that a limb holds** is the bits of the lowest limb below it, however many limbs stand above. -/
theorem low_limb_mod {w k x : Nat} (hk : k ≤ w) (xs : List Nat) : value (2 ^ w) (x :: xs) % 2 ^ k = x &&& (2 ^ k - 1) := by
  have h : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.and_two_pow_sub_one_eq_mod, value, h, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- **A product by a power of two is a shift.** -/
theorem shl_mul {w : Nat} (hw : 0 < w) {xs ys : List Nat} (hx : Limbs (2 ^ w) xs) {k : Nat} (h : log2Exact w ys = some k) :
    value (2 ^ w) (shlMag w xs k) = value (2 ^ w) xs * value (2 ^ w) ys := by
  rw [(shlMag_right hw hx k).1, log2Exact_right h, Nat.shiftLeft_eq]

/-- `pow_mag` for a square of a number without zeros in its lowest limb: `mul_mag`, which is taken here for the product. -/
theorem square_right (x : Nat) : x * x = x ^ 2 := (Nat.pow_two x).symm

/-- `pow_room` holds the limbs of any two numbers whose product is made last: of `bits * k` binary digits and of `bits * m`, for `k + m = e`. -/
theorem pow_room_products {w bits k m : Nat} (hw : 0 < w) :
    (bits * k + (w - 1)) / w + (bits * m + (w - 1)) / w ≤ (bits * (k + m) + (w - 1)) / w + 1 := by
  rw [Nat.mul_add]
  generalize bits * k = a
  generalize bits * m = b
  have h1 := Nat.div_add_mod (a + (w - 1)) w
  have h2 := Nat.div_add_mod (b + (w - 1)) w
  have h3 := Nat.div_add_mod (a + b + (w - 1)) w
  have l1 := Nat.mod_lt (a + (w - 1)) hw
  have l2 := Nat.mod_lt (b + (w - 1)) hw
  have l3 := Nat.mod_lt (a + b + (w - 1)) hw
  generalize (a + (w - 1)) / w = p at *
  generalize (b + (w - 1)) / w = q at *
  generalize (a + b + (w - 1)) / w = r at *
  apply Nat.le_of_not_lt
  intro lt
  have : w * (r + 2) ≤ w * (p + q) := Nat.mul_le_mul_left w (by omega)
  rw [Nat.mul_add, Nat.mul_add] at this
  omega

/-- `pow_room`: as many limbs as `w` goes into `e` times the bits (and one more), or for a power of two what its one bit takes. -/
theorem pow_room_right {w bits n e : Nat} (hw : 0 < w) (h : n < 2 ^ bits) (he : 0 < e) : n ^ e < (2 ^ w) ^ ((bits * e + (w - 1)) / w) := by
  have h1 : n ^ e < (2 ^ bits) ^ e := Nat.pow_lt_pow_left h (by omega)
  have h2 : bits * e ≤ w * ((bits * e + (w - 1)) / w) := by
    have := Nat.div_add_mod (bits * e + (w - 1)) w
    have := Nat.mod_lt (bits * e + (w - 1)) hw
    omega
  rw [← Nat.pow_mul] at h1 ⊢
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

end BigNumbers

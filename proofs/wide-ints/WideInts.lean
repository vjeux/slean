/-!
# `Int`s and `Nat`s computed in 128 bits

Lean's runtime has an `Int` from 2^31 on as an object with a sign and digits to the base 2^64, and a `Nat` from 2^63 on. slean-rt computes
with two of them in 128 bits, where they and the result have room there, and by their digits otherwise (`wide` and `in_wide`, `wide_mag` and
`in_wide_mag` in `engines/slean-rt/src/nat.rs`). This file has those functions as they stand there, on bit vectors, and proves that
whatever they answer is what Lean's own definition of the operation gives (`WideInts.right`, `WideInts.compares`, `WideInts.right_nat`).

**What it takes for granted:** that Rust's `i128` is 128 bits in two's complement, whose `checked_…` functions are what `Op.checked` says
(the library's own text, `core/src/num/int_macros.rs`, as it stands in Rust 1.100.1: whoever takes a newer Rust reads it again), that `u128`
is 128 bits, and that `Int::from_parts` and `Nat::from_limbs` make the object by the sign and the number that the digits stand for alone, as
they do for the numbers that are computed by digits.
-/

namespace WideInts

/-- Rust's `i128`. -/
abbrev I128 := BitVec 128

/-- A number as the runtime holds it: a small one as an `i64`, any other by its sign and its digits, the lowest first. -/
inductive Num where
  | small (n : BitVec 64)
  | big (belowZero : Bool) (digits : List (BitVec 64))

def magnitude : List (BitVec 64) → Nat
  | [] => 0
  | d :: ds => d.toNat + 2 ^ 64 * magnitude ds

def signed (belowZero : Bool) (n : Nat) : Int := if belowZero then -n else n

/-- The number that it stands for. -/
def Num.toInt : Num → Int
  | .small n => n.toInt
  | .big belowZero digits => signed belowZero (magnitude digits)

/-- `i128::try_from(n)`, where that's a number, with its sign. -/
def withSign (belowZero : Bool) (n : BitVec 128) : Option I128 :=
  if n.msb then none else some (if belowZero then -n else n)

/-- `wide_mag` -/
def wideMag : List (BitVec 64) → Option (BitVec 128)
  | [] => some 0
  | [n] => some (n.setWidth 128)
  | [low, high] => some (high.setWidth 128 <<< 64 ||| low.setWidth 128)
  | _ => none

/-- `digits` -/
def digits (n : BitVec 128) : List (BitVec 64) := [n.setWidth 64, (n >>> 64).setWidth 64]

/-- `wide` -/
def wide : Num → Option I128
  | .small n => some (n.signExtend 128)
  | .big belowZero m => do withSign belowZero (← wideMag m)

/-- `of_wide`: `Int::from_parts(n < 0, &digits(n.unsigned_abs()))` -/
def ofWide (n : I128) : Num := .big (n.slt 0) (digits n.abs)

inductive Op where
  | neg | add | sub | mul | div | mod | ediv | emod
  deriving Repr, DecidableEq

/-- What Lean defines the operation to be. (The runtime's `lean_int_div` and `lean_int_mod` are `Int.tdiv` and `Int.tmod`.) -/
def Op.lean : Op → Int → Int → Int
  | .neg, a, _ => -a
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a.tdiv b
  | .mod, a, b => a.tmod b
  | .ediv, a, b => a / b
  | .emod, a, b => a % b

/-- What has no quotient: anything by 0, and the least number by -1. -/
def noQuotient (x y : I128) : Bool := y == 0 || (x == BitVec.intMin 128 && y == -1)

/-- Rust's `checked_…` for it (`core/src/num/int_macros.rs`, Rust 1.100.1). -/
def Op.checked (op : Op) (x y : I128) : Option I128 :=
  match op with
  | .neg => if x == BitVec.intMin 128 then none else some (-x)
  | .add => if x.saddOverflow y then none else some (x + y)
  | .sub => if x.ssubOverflow y then none else some (x - y)
  | .mul => if x.smulOverflow y then none else some (x * y)
  | .div => if noQuotient x y then none else some (x.sdiv y)
  | .mod => if noQuotient x y then none else some (x.srem y)
  | .ediv => if noQuotient x y then none else
    some (if (x.srem y).slt 0 then if (0 : I128).slt y then x.sdiv y - 1 else x.sdiv y + 1 else x.sdiv y)
  | .emod => if noQuotient x y then none else some (if (x.srem y).slt 0 then x.srem y + y.abs else x.srem y)

/-- `in_wide` -/
def inWide (op : Op) (a b : Num) : Option Num := do
  return ofWide (← op.checked (← wide a) (← wide b))

/-- The two operations on `Nat`s that are computed in 128 bits, as Lean defines them, and `u128`'s `checked_…` for them. -/
inductive NatOp where
  | div | mod
  deriving Repr, DecidableEq

def NatOp.lean : NatOp → Nat → Nat → Nat
  | .div, a, b => a / b
  | .mod, a, b => a % b

def NatOp.checked (op : NatOp) (x y : BitVec 128) : Option (BitVec 128) :=
  if y == 0 then none else some (match op with | .div => x.udiv y | .mod => x.umod y)

/-- `in_wide_mag`: the digits that it answers with -/
def inWideMag (op : NatOp) (a b : List (BitVec 64)) : Option (List (BitVec 64)) := do
  return digits (← op.checked (← wideMag a) (← wideMag b))

/-! ## The proof -/

theorem withSign_toInt {s n x} (h : withSign s n = some x) : x.toInt = signed s n.toNat := by
  unfold withSign at h
  split at h
  · cases h
  · rename_i hm
    have hm : n.msb = false := by simpa using hm
    have hn : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_msb hm
    have lt : n.toNat < 2 ^ 127 := by
      have := BitVec.toNat_lt_of_msb_false hm
      simpa using this
    cases h
    cases s
    · simpa [signed] using hn
    · have ne : n ≠ BitVec.intMin 128 := by
        intro e
        rw [e] at hm
        exact absurd hm (by decide)
      simp only [signed, ite_true]
      rw [BitVec.toInt_neg_of_ne_intMin ne, hn]

theorem wideMag_toNat {m x} (h : wideMag m = some x) : x.toNat = magnitude m := by
  match m, h with
  | [], h => cases h; rfl
  | [n], h =>
    cases h
    simp [magnitude, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show n.toNat < 2 ^ 128 by have := n.isLt; omega)]
  | [low, high], h =>
    cases h
    have l := low.isLt
    have r := high.isLt
    simp only [magnitude, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show high.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show low.toNat < 2 ^ 128 by omega),
      Nat.mod_eq_of_lt (show high.toNat * 2 ^ 64 < 2 ^ 128 by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt l, Nat.shiftLeft_eq]
    omega
  | _ :: _ :: _ :: _, h => cases h

theorem digits_magnitude (n : BitVec 128) : magnitude (digits n) = n.toNat := by
  have := n.isLt
  simp only [digits, magnitude, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem wide_big {s m x} (h : wide (.big s m) = some x) : ∃ n, wideMag m = some n ∧ withSign s n = some x := by
  match e : wideMag m with
  | none => simp [wide, e] at h
  | some n => exact ⟨n, rfl, by simpa [wide, e] using h⟩

theorem wide_toInt {a x} (h : wide a = some x) : x.toInt = a.toInt := by
  match a, h with
  | .small n, h =>
    cases h
    exact BitVec.toInt_signExtend_of_le (by decide)
  | .big s m, h =>
    obtain ⟨n, hn, h⟩ := wide_big h
    rw [withSign_toInt h, wideMag_toNat hn]
    rfl

/-- (`i128`'s least number has no digits that `wide` takes.) -/
theorem wide_inside {a x} (h : wide a = some x) : x ≠ BitVec.intMin 128 := by
  intro e
  have least : x.toInt = -2 ^ 127 := by rw [e]; decide
  have of : ∀ {s n}, withSign s n = some x → False := fun {s n} h => by
    have v := withSign_toInt h
    unfold withSign at h
    split at h
    · cases h
    · rename_i hm
      have := BitVec.toNat_lt_of_msb_false (by simpa using hm)
      rw [least] at v
      cases s <;> simp [signed] at v <;> omega
  match a, h with
  | .small n, h =>
    have := wide_toInt h
    have := BitVec.le_toInt n
    simp only [Num.toInt] at *
    omega
  | .big _ _, h => obtain ⟨_, _, h⟩ := wide_big h; exact of h

theorem abs_toNat (n : I128) : n.abs.toNat = n.toInt.natAbs := by
  rw [BitVec.toNat_abs, BitVec.toInt_eq_msb_cond]
  have := n.isLt
  split <;> omega

theorem lt_zero {n : I128} : n.slt 0 = true ↔ n.toInt < 0 := by
  rw [BitVec.slt_iff_toInt_lt]
  exact Iff.of_eq (congrArg (n.toInt < ·) (by decide))

theorem zero_lt {n : I128} : (0 : I128).slt n = true ↔ 0 < n.toInt := by
  rw [BitVec.slt_iff_toInt_lt]
  exact Iff.of_eq (congrArg (· < n.toInt) (by decide))

theorem ofWide_toInt (n : I128) : (ofWide n).toInt = n.toInt := by
  unfold ofWide Num.toInt signed
  simp only
  rw [digits_magnitude, abs_toNat]
  have z := @lt_zero n
  cases h : n.slt 0
  · have : ¬ n.toInt < 0 := fun lt => by rw [z.mpr lt] at h; cases h
    simp; omega
  · have : n.toInt < 0 := z.mp h
    simp; omega

theorem bounds (n : I128) : -2 ^ 127 ≤ n.toInt ∧ n.toInt < 2 ^ 127 := by
  have a := n.isLt
  rw [BitVec.toInt_eq_msb_cond]
  cases h : n.msb
  · have := BitVec.toNat_lt_of_msb_false h
    simp; omega
  · have := BitVec.toNat_ge_of_msb_true h
    simp; omega

theorem quotient {x y : I128} (h : noQuotient x y = false) :
    y.toInt ≠ 0 ∧ (x.sdiv y).toInt = x.toInt.tdiv y.toInt ∧ (x.srem y).toInt = x.toInt.tmod y.toInt := by
  simp only [noQuotient, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff] at h
  refine ⟨fun e => h.1 (BitVec.eq_of_toInt_eq (by rw [e]; decide)), ?_, BitVec.toInt_srem x y⟩
  exact BitVec.toInt_sdiv_of_ne_or_ne x y h.2

/-- A number whose value is a sum that has room is that sum. -/
theorem add_toInt {x y : I128} (low : -2 ^ 127 ≤ x.toInt + y.toInt) (high : x.toInt + y.toInt < 2 ^ 127) :
    (x + y).toInt = x.toInt + y.toInt :=
  BitVec.toInt_add_of_not_saddOverflow (by simp [BitVec.saddOverflow]; omega)

/-- Where the remainder isn't 0, the quotient is at least 1 away from the ends of what has room. -/
theorem quotient_inside {a b : Int} (hb : b ≠ 0) (r : a.tmod b ≠ 0) (low : -2 ^ 127 ≤ a) (high : a < 2 ^ 127) :
    -2 ^ 127 < a.tdiv b ∧ a.tdiv b < 2 ^ 127 - 1 := by
  have two : 2 ≤ b.natAbs := by
    have one : b ≠ 1 := fun e => r (by rw [e]; exact Int.tmod_one a)
    have minus : b ≠ -1 := fun e => r (by rw [e, Int.tmod_neg]; exact Int.tmod_one a)
    omega
  have q := Int.natAbs_tdiv a b
  have : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left two (by decide)
  have : (a.tdiv b).natAbs ≤ a.natAbs / 2 := by rw [q]; exact this
  omega

/-- When the remainder that's rounded towards 0 is below 0. -/
theorem tmod_lt_zero (a : Int) {b : Int} (hb : b ≠ 0) : a.tmod b < 0 ↔ ¬ (0 ≤ a ∨ b ∣ a) := by
  constructor
  · intro lt h
    cases h with
    | inl h => exact absurd (Int.tmod_nonneg b h) (by omega)
    | inr h => rw [Int.tmod_eq_zero_of_dvd h] at lt; omega
  · intro h
    have := Int.emod_lt a hb
    have e := @Int.tmod_eq_emod a b
    simp only [h, ite_false] at e
    omega

/-- What `checked` answers is the operation's own value. -/
theorem checked_right (op : Op) (x y : I128) (inside : y ≠ BitVec.intMin 128) {z} (h : op.checked x y = some z) :
    z.toInt = op.lean x.toInt y.toInt := by
  have bx := bounds x
  have by' := bounds y
  cases op <;> simp only [Op.checked] at h <;> split at h <;> try (cases h; done)
  case neg ne =>
    cases h
    exact BitVec.toInt_neg_of_ne_intMin (by simpa using ne)
  case add ne =>
    cases h
    exact BitVec.toInt_add_of_not_saddOverflow (by simpa using ne)
  case sub ne =>
    cases h
    exact BitVec.toInt_sub_of_not_ssubOverflow (by simpa using ne)
  case mul ne =>
    cases h
    exact BitVec.toInt_mul_of_not_smulOverflow (by simpa using ne)
  case div ne =>
    cases h
    exact (quotient (by simpa using ne)).2.1
  case mod ne =>
    cases h
    exact (quotient (by simpa using ne)).2.2
  case ediv ne =>
    obtain ⟨hy, q, r⟩ := quotient (x := x) (y := y) (by simpa using ne)
    cases h
    simp only [Op.lean]
    rw [Int.ediv_eq_tdiv, ← q]
    have one : (1 : I128).toInt = 1 := by decide
    split
    · rename_i lt
      have lt := r ▸ lt_zero.mp lt
      have room := quotient_inside hy (by omega) bx.1 bx.2
      rw [← q] at room
      simp only [(tmod_lt_zero _ hy).mp lt, ite_false]
      split
      · rename_i pos
        have sign := Int.sign_eq_one_of_pos (zero_lt.mp pos)
        rw [sign, ← one]
        exact BitVec.toInt_sub_of_not_ssubOverflow (by simp [BitVec.ssubOverflow]; omega)
      · rename_i pos
        have : y.toInt < 0 := by
          have := mt zero_lt.mpr pos
          omega
        rw [Int.sign_eq_neg_one_of_neg this, add_toInt (by omega) (by omega), one]
        omega
    · rename_i lt
      have : 0 ≤ x.toInt ∨ y.toInt ∣ x.toInt := Decidable.byContradiction fun h =>
        lt (lt_zero.mpr (r ▸ (tmod_lt_zero _ hy).mpr h))
      simp only [this, ite_true]
      omega
  case emod ne =>
    obtain ⟨hy, q, r⟩ := quotient (x := x) (y := y) (by simpa using ne)
    cases h
    simp only [Op.lean]
    rw [Int.emod_eq_tmod, ← r]
    split
    · rename_i lt
      have lt := r ▸ lt_zero.mp lt
      have low := Int.emod_nonneg x.toInt hy
      have high := Int.emod_lt x.toInt hy
      simp only [Int.emod_eq_tmod, (tmod_lt_zero _ hy).mp lt, ite_false, ← r] at low high ⊢
      have ya : y.abs.toInt = y.toInt.natAbs := BitVec.toInt_abs_eq_natAbs_of_ne_intMin inside
      rw [add_toInt (by rw [ya]; omega) (by rw [ya]; omega), ya]
    · rename_i lt
      have : 0 ≤ x.toInt ∨ y.toInt ∣ x.toInt := Decidable.byContradiction fun h =>
        lt (lt_zero.mpr (r ▸ (tmod_lt_zero _ hy).mpr h))
      simp only [this, ite_true]
      omega

/-- **Whatever is computed in 128 bits is what Lean defines**, for every two numbers and each operation. -/
theorem right (op : Op) (a b n : Num) (h : inWide op a b = some n) : n.toInt = op.lean a.toInt b.toInt := by
  unfold inWide at h
  match hx : wide a, hy : wide b with
  | none, _ => simp [hx] at h
  | some x, none => simp [hx, hy] at h
  | some x, some y =>
    match hz : op.checked x y with
    | none => simp [hx, hy, hz] at h
    | some z =>
      simp only [hx, hy, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      rw [← h, ofWide_toInt, checked_right op x y (wide_inside hy) hz, wide_toInt hx, wide_toInt hy]

/-- (There are such numbers: `-7 / (2^64 + 5)` is computed there, and is -1.) -/
example : (inWide .ediv (.small (-7)) (.big false [5, 1])).map Num.toInt = some (-1) := by decide

/-- **And two that have room there compare as Lean's do.** -/
theorem compares {a b : Num} {x y} (hx : wide a = some x) (hy : wide b = some y) :
    (x.sle y ↔ a.toInt ≤ b.toInt) ∧ (x.slt y ↔ a.toInt < b.toInt) := by
  rw [← wide_toInt hx, ← wide_toInt hy]
  exact ⟨BitVec.sle_iff_toInt_le, BitVec.slt_iff_toInt_lt⟩
/-- **Whatever is computed of two `Nat`s in 128 bits is what Lean defines**, too. -/
theorem right_nat (op : NatOp) (a b n : List (BitVec 64)) (h : inWideMag op a b = some n) :
    magnitude n = op.lean (magnitude a) (magnitude b) := by
  unfold inWideMag at h
  match hx : wideMag a, hy : wideMag b with
  | none, _ => simp [hx] at h
  | some x, none => simp [hx, hy] at h
  | some x, some y =>
    match hz : op.checked x y with
    | none => simp [hx, hy, hz] at h
    | some z =>
      simp only [hx, hy, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      rw [← h, digits_magnitude, ← wideMag_toNat hx, ← wideMag_toNat hy]
      unfold NatOp.checked at hz
      split at hz
      · cases hz
      · cases hz
        cases op
        · exact BitVec.toNat_udiv
        · exact BitVec.toNat_umod

end WideInts

#print axioms WideInts.right
#print axioms WideInts.compares
#print axioms WideInts.right_nat

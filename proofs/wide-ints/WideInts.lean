/-!
# `Int`s and `Nat`s computed in 128 bits

Lean's runtime has an `Int` from 2^31 on as an object with a sign and digits to the base 2^64, and a `Nat` from 2^63 on. slean-rt computes
with two of them in 128 bits, where they and the result have room there, and by their digits otherwise (`wide` and `in_wide`; `wide_mag`, `wide_nat` and
`in_wide_nat`, which takes two `Nat`s that fit in words as words, in `engines/slean-rt/src/nat.rs`), and so do the kernel's numbers (`Natural` in
`engines/slean-base/src/number.rs`). This file has those functions as they stand there, on bit vectors, and proves that
whatever they answer is what Lean's own definition of the operation gives (`WideInts.right`, `WideInts.right_nat`). (Everything else is computed
by the digits: `proofs/big-numbers`.)

**What it takes for granted:** that Rust's `i128` is 128 bits in two's complement, whose `checked_…` functions are what `Op.checked` says
(the library's own text, `core/src/num/int_macros.rs`, as it stands in Rust 1.100.1: whoever takes a newer Rust reads it again), that `u64` and `u128`
are 64 and 128 bits, whose `checked_…` functions are what `NatOp.checked` says, and that `Int::from_parts`, `Nat::from_limbs` and `Nat::from_u64` make the
object by the sign and the number that the digits stand for alone, as they do for the numbers that are computed by digits.

| here | in the code | as read |
|---|---|---|
| `withSign`, `wide` | `engines/slean-rt/src/nat.rs` `wide` | `8b90aced` |
| `ofWide` | `engines/slean-rt/src/nat.rs` `of_wide` | `e4ac876e` |
| `inWide` | `engines/slean-rt/src/nat.rs` `in_wide` | `acefe098` |
| `wideMag` | `engines/slean-base/src/mag.rs` `wide_mag` | `dace2e8a` |
| `wideNat` | `engines/slean-rt/src/nat.rs` `wide_nat` | `858365bc` |
| `digits` | `engines/slean-rt/src/nat.rs` `digits` | `5e881faf` |
| `digits`; a word where one is enough | `engines/slean-rt/src/nat.rs` `of_wide_nat` | `7074dd18` |
| `inWideNat` | `engines/slean-rt/src/nat.rs` `in_wide_nat` | `d15faefa` |
| `digits`; a word where one is enough | `engines/slean-base/src/number.rs` `Natural::of_wide` | `804c700e` |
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
  | add | sub | mul | div | mod | ediv | emod
  deriving Repr, DecidableEq

/-- What Lean defines the operation to be. (The runtime's `lean_int_div` and `lean_int_mod` are `Int.tdiv` and `Int.tmod`.) -/
def Op.lean : Op → Int → Int → Int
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

/-- `wide_nat`: a boxed number's word, or the digits of one that isn't below 0 (which `unsafe` code can make). -/
def wideNat : Num → Option (BitVec 128)
  | .small n => some (n.setWidth 128)
  | .big false m => wideMag m
  | .big true _ => none

/-- The natural number that it stands for. -/
def Num.toNat : Num → Nat
  | .small n => n.toNat
  | .big _ digits => magnitude digits

/-- The operations on `Nat`s that are computed in words and in 128 bits, as Lean defines them, and `u64`'s and `u128`'s `checked_…` for them. (A
difference below 0 has no answer there: nothing is left then, `nothing_left`.) -/
inductive NatOp where
  | div | mod | sub
  deriving Repr, DecidableEq

def NatOp.lean : NatOp → Nat → Nat → Nat
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .sub, a, b => a - b

def NatOp.checked {w : Nat} (op : NatOp) (x y : BitVec w) : Option (BitVec w) :=
  match op with
  | .div => if y == 0 then none else some (x.udiv y)
  | .mod => if y == 0 then none else some (x.umod y)
  | .sub => if x < y then none else some (x - y)

/-- `in_wide_nat`: the digits that it answers with. -/
def inWideNat (op : NatOp) (a b : Option (BitVec 128)) : Option (List (BitVec 64)) := do
  let x ← a
  let y ← b
  if (x ||| y) >>> 64 == 0 then return [← op.checked (x.setWidth 64) (y.setWidth 64)] else return digits (← op.checked x y)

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

/-- What `checked` answers is the operation's own value, of any width. -/
theorem NatOp.checked_right {w : Nat} (op : NatOp) (x y : BitVec w) {z} (h : op.checked x y = some z) : z.toNat = op.lean x.toNat y.toNat := by
  cases op <;> simp only [NatOp.checked] at h <;> split at h <;> cases h
  · exact BitVec.toNat_udiv
  · exact BitVec.toNat_umod
  · rename_i ge
    exact BitVec.toNat_sub_of_le (BitVec.not_lt.mp ge)

theorem wideNat_toNat {a x} (h : wideNat a = some x) : x.toNat = a.toNat := by
  match a, h with
  | .small n, h =>
    cases h
    have := n.isLt
    simp [Num.toNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show n.toNat < 2 ^ 128 by omega)]
  | .big false _, h => exact wideMag_toNat h

/-- **Whatever is computed of two `Nat`s in words or in 128 bits is what Lean defines**, too. -/
theorem right_wide_nat (op : NatOp) (x y : BitVec 128) (n : List (BitVec 64)) (h : inWideNat op (some x) (some y) = some n) :
    magnitude n = op.lean x.toNat y.toNat := by
  simp only [inWideNat, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · rename_i small
    -- both fit in words
    have small : (x ||| y).toNat < 2 ^ 64 := by
      have h := congrArg BitVec.toNat (show (x ||| y) >>> 64 = 0 by simpa using small)
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
      have : (x ||| y).toNat / 2 ^ 64 = 0 := h
      omega
    rw [BitVec.toNat_or] at small
    have hx : (x.setWidth 64).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.left_le_or small)]
    have hy : (y.setWidth 64).toNat = y.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.right_le_or small)]
    match hz : op.checked (x.setWidth 64) (y.setWidth 64) with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      have right := op.checked_right _ _ hz
      rw [hx, hy] at right
      rw [← h, ← right]
      simp [magnitude]
  · match hz : op.checked x y with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      rw [← h, digits_magnitude, op.checked_right _ _ hz]

/-- Two natural numbers' difference has no answer there only where the second one is the larger one. -/
theorem no_difference (x y : BitVec 128) (h : inWideNat .sub (some x) (some y) = none) : x.toNat < y.toNat := by
  simp only [inWideNat, Option.bind_eq_bind, Option.bind_some, NatOp.checked] at h
  split at h
  · split at h
    · rename_i less
      have less : x.toNat % 2 ^ 64 < y.toNat % 2 ^ 64 := by simpa [BitVec.lt_def, BitVec.toNat_setWidth] using less
      rename_i small _
      have small : (x ||| y).toNat < 2 ^ 64 := by
        have h := congrArg BitVec.toNat (show (x ||| y) >>> 64 = 0 by simpa using small)
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
        have : (x ||| y).toNat / 2 ^ 64 = 0 := h
        omega
      rw [BitVec.toNat_or] at small
      rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.left_le_or small), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.right_le_or small)] at less
    · cases h
  · split at h
    · rename_i less
      exact BitVec.lt_def.mp less
    · cases h

theorem magnitude_pos {m : List (BitVec 64)} (ne : m ≠ []) (top : m.getLast? ≠ some 0) : 0 < magnitude m := by
  induction m with
  | nil => exact absurd rfl ne
  | cons d ds ih =>
    rw [magnitude]
    match ds with
    | [] =>
      have : d.toNat ≠ 0 := fun e => top (by rw [List.getLast?_singleton, BitVec.eq_of_toNat_eq (y := 0) e])
      simp only [magnitude]
      omega
    | e :: es =>
      have := ih (by simp) (by rwa [List.getLast?_cons_cons] at top)
      omega

/-- **Where `big_sub` has a first number in 128 bits and no difference there, nothing is left** of it, if the second one is an object that isn't below zero: that
one is the larger, by its value or by its length. (`top`: its highest limb isn't 0.) -/
theorem nothing_left {a : Num} {x : BitVec 128} {m : List (BitVec 64)} (hx : wideNat a = some x) (top : m.getLast? ≠ some 0)
    (h : inWideNat .sub (wideNat a) (wideNat (.big false m)) = none) : a.toNat - (Num.big false m).toNat = 0 := by
  have less : x.toNat < magnitude m := by
    match hy : wideNat (.big false m) with
    | some y =>
      rw [hx, hy] at h
      rw [← wideMag_toNat (show wideMag m = some y from hy)]
      exact no_difference x y h
    | none =>
      match m, hy with
      | _ :: _ :: d :: ds, _ =>
        have above := magnitude_pos (m := d :: ds) (by simp) (by simpa [List.getLast?_cons_cons] using top)
        have := x.isLt
        rw [magnitude, magnitude]
        omega
  rw [← wideNat_toNat hx]
  exact Nat.sub_eq_zero_of_le (Nat.le_of_lt less)

/-- **Two words' product has room in 128 bits** (the kernel's `Natural::times`; its `minus` and `rest` are `NatOp.sub` and `NatOp.mod`). -/
theorem words_product (x y : BitVec 64) : magnitude (digits (x.setWidth 128 * y.setWidth 128)) = x.toNat * y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have p : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
  have wx : (x.setWidth 128).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have wy : (y.setWidth 128).toNat = y.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [digits_magnitude, BitVec.toNat_mul, wx, wy]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Two words' sum** is what `overflowing_add` gives, with a 1 above it where it says that there was a carry (the kernel's `Natural::plus`). -/
theorem words_sum (x y : BitVec 64) :
    magnitude (if BitVec.uaddOverflow x y then [x + y, 1] else [x + y]) = x.toNat + y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  split
  · rename_i h
    have : 2 ^ 64 ≤ x.toNat + y.toNat := by simpa [BitVec.uaddOverflow] using h
    simp only [magnitude, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide]
    omega
  · rename_i h
    have : x.toNat + y.toNat < 2 ^ 64 := by simpa [BitVec.uaddOverflow] using h
    simp only [magnitude, BitVec.toNat_add]
    omega

/-- So by the objects (`big_div`, `big_mod`, `big_sub`), and by the limbs of a boxed or a big number alike (`big_div_exact`). -/
theorem right_nat (op : NatOp) (a b : Num) (n : List (BitVec 64)) (h : inWideNat op (wideNat a) (wideNat b) = some n) :
    magnitude n = op.lean a.toNat b.toNat := by
  match hx : wideNat a, hy : wideNat b with
  | none, _ => simp [inWideNat, hx] at h
  | some x, none => simp [inWideNat, hx, hy] at h
  | some x, some y => rw [hx, hy] at h; rw [right_wide_nat op x y n h, wideNat_toNat hx, wideNat_toNat hy]

theorem right_mag (op : NatOp) (a b n : List (BitVec 64)) (h : inWideNat op (wideMag a) (wideMag b) = some n) :
    magnitude n = op.lean (magnitude a) (magnitude b) := by
  match hx : wideMag a, hy : wideMag b with
  | none, _ => simp [inWideNat, hx] at h
  | some x, none => simp [inWideNat, hx, hy] at h
  | some x, some y => rw [hx, hy] at h; rw [right_wide_nat op x y n h, wideMag_toNat hx, wideMag_toNat hy]

/-- **What the kernel's numbers compute in 128 bits** (`Natural::difference`, `quotient`, `rest` and `div_rem`, which don't ask first whether two words are enough)
is what Lean defines, too. -/
theorem wide_right (op : NatOp) (a b : List (BitVec 64)) {x y z : BitVec 128} (hx : wideMag a = some x) (hy : wideMag b = some y)
    (h : op.checked x y = some z) : magnitude (digits z) = op.lean (magnitude a) (magnitude b) := by
  rw [digits_magnitude, op.checked_right _ _ h, wideMag_toNat hx, wideMag_toNat hy]

/-- (There are such numbers: `(2^64 + 5) - 6` is computed in 128 bits, and `7 - 9` has no answer there.) -/
example : inWideNat .sub (wideNat (.big false [5, 1])) (wideNat (.small 6)) = some [18446744073709551615, 0] := by decide
example : inWideNat .sub (wideNat (.small 7)) (wideNat (.small 9)) = none := by decide
example : inWideNat .sub (wideNat (.big false [7, 1])) (wideNat (.big false [0, 0, 1])) = none := by decide

end WideInts

#print axioms WideInts.right
#print axioms WideInts.right_nat
#print axioms WideInts.right_mag
#print axioms WideInts.wide_right
#print axioms WideInts.nothing_left
#print axioms WideInts.words_product
#print axioms WideInts.words_sum

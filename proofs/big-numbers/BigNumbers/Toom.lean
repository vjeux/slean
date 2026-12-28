import BigNumbers.Karatsuba
import BigNumbers.Exact
import BigNumbers.Division

/-!
# Toom and Cook's products

The numbers' thirds (Toom-3) or quarters (Toom-4) are the coefficients of two polynomials. Their values at so many points are multiplied, and the product's
coefficients are found from these products by a few steps on numbers of a fixed length. The points are GMP's ("Toom 3-Way Multiplication" and "Toom
4-Way Multiplication" in its manual): 0, 1, −1, 2, ∞ and 0, 1/2, −1/2, 1, −1, 2, ∞. The steps follow M. Bodrato and A. Zanoni's sequences, with the
sign of each value that may be below 0 taken in their first steps, so that what's divided is above 0. A step adds, takes away, shifts and adds or takes
away (`combined`), or divides exactly by `2^S·D` for a `D` that divides `β − 1` (`exact`), modulo `β^n` for the `n` limbs of its number: a value may be
below 0 for a while.

The steps are a program here (`Step`). It runs on limbs as the code runs it (`exec`), and on linear forms in the product's coefficients (`run`).
`exec_right` says that where the forms come out as the coefficients, and every division is of a form whose integers are all above 0 (or 0) and multiples
of the divisor, with a sum that leaves room below `β^n`, the limbs that come out are the coefficients. For each way's program and each sign of its values
at −1 and −1/2, `decide` computes that this is so (`toom3Steps_right`, `toom4Steps_right`).

Around it: the values at the points (`values3_right`, `atOne_right`, `atHalf_right`, `atTwo_right`), the products of the values as the forms the steps
start from (`toom3Products_right`, `toom4Products_right`), and the coefficients put where they go (`recompose3_right`, `recompose4_right`). Then
`toom3_right` and `toom4_right` say that each way is the product of any numbers of which the shorter one has a top third, or a top quarter, given a `mul`
that gives the products of the values. Toom-4/2 (`toom42`, a number in quarters by one in halves, GMP's manual's "Unbalanced Multiplication") takes the
same five points and Toom-3's steps (`toom42_right`). A square is the same way with `same`, and its values at −1 and −1/2 are taken as above 0. `mulMag_toom_right`
puts it together: `mul_mag` with `multiply` and these ways is the product, for any limits. Only the transform's products are taken as given.

| here | in the code | as read |
|---|---|---|
| `Op`, `combined` | `engines/slean-base/src/mag/toom.rs` `combined` | `ccc1419d` |
| `exact`, `dbm` | `engines/slean-base/src/mag/toom.rs` `exact` | `26354432` |
| `exact`, `D = 1` | `engines/slean-base/src/mag/toom.rs` `shifted_down` | `9e199b5b` |
| `sign` | `engines/slean-base/src/mag/toom.rs` `sign` | `f51cec1d` |
| `values3` | `engines/slean-base/src/mag/mul.rs` `values` | `a9397e46` |
| `toom3Products`, `toom3` | `engines/slean-base/src/mag/mul.rs` `toom3` | `bece7aab` |
| `toom3Steps`, `recompose3` | `engines/slean-base/src/mag/mul.rs` `interpolate3` | `f30b61cd` |
| `halves2`, `toom42Products`, `toom42` | `engines/slean-base/src/mag/toom.rs` `toom42` | `6ac15a54` |
| `values4` | `engines/slean-base/src/mag/toom.rs` `quarters` | `95701715` |
| `atOne` | `engines/slean-base/src/mag/toom.rs` `at_one` | `07e996ed` |
| `atHalf` | `engines/slean-base/src/mag/toom.rs` `at_half` | `85afcc5e` |
| `atTwo` | `engines/slean-base/src/mag/toom.rs` `at_two` | `4ab635df` |
| `toom4Products`, `toom4` | `engines/slean-base/src/mag/toom.rs` `toom44` | `2c5cc418` |
| `toom4Products`, `mul same` | `engines/slean-base/src/mag/toom.rs` `product_of` | `a76022c1` |
| `toom4Steps`, `recompose4` | `engines/slean-base/src/mag/toom.rs` `interpolate` | `c5ba3b2e` |
| `horner`, `hornerSum` | `engines/slean-base/src/mag/toom.rs` `horner` | `152426db` |
| `evenOdd` | `engines/slean-base/src/mag/toom.rs` `pair` | `b1163d51` |
| `sixth` | `engines/slean-base/src/mag/toom.rs` `sixths` | `8da48e9f` |
| `values6` | `engines/slean-base/src/mag/toom.rs` `at_pair` | `0f1c7bcf` |
| `toom6Products`, `toom6` | `engines/slean-base/src/mag/toom.rs` `toom66` | `d95f96f5` |
| `toom6Steps`, `recompose6` | `engines/slean-base/src/mag/toom.rs` `interpolate6` | `f2e90960` |
| `toom32Products`, `toom32` | `engines/slean-base/src/mag/toom.rs` `toom32` | `65cf074b` |
| `toom32Steps`, `recompose32` | `engines/slean-base/src/mag/toom.rs` `interpolate32` | `271b2467` |
| `toom43Products`, `toom43` | `engines/slean-base/src/mag/toom.rs` `toom43` | `6febc98b` |
| `toom43Steps`, `recompose43` | `engines/slean-base/src/mag/toom.rs` `interpolate43` | `26acc708` |
| `fifth` | `engines/slean-base/src/mag/toom.rs` `fifths` | `b6abef70` |
| `toom53Products`, `toom53` | `engines/slean-base/src/mag/toom.rs` `toom53` | `d7fd1530` |
| `toom63Products`, `toom63` | `engines/slean-base/src/mag/toom.rs` `toom63` | `1e114896` |
| `toom54Products`, `toom54` | `engines/slean-base/src/mag/toom.rs` `toom54` | `461e8226` |
| `toom63Products`, `toom54Products`, `recompose8` | `engines/slean-base/src/mag/toom.rs` `ends8` | `2ae8a00f` |
| `toom8Steps`, `recompose8` | `engines/slean-base/src/mag/toom.rs` `interpolate8` | `5ceddb8d` |
| `Step.odd`, `belowByLimb` | `engines/slean-base/src/mag/toom.rs` `exact_odd` | `fe1d3ca8` |
-/

namespace BigNumbers

/-! ## Two numbers shifted and added, or taken one from the other: `combined` -/

/-- `combined`'s operation: `r·2^R + x·2^X`, `r·2^R − x·2^X` or `x·2^X − r·2^R`. -/
inductive Op where
  | plus
  | minus
  | less
  deriving DecidableEq, Repr

/-- `combined::<R, X, OP>`: `r` shifted, `x` with zeros above it to the length of `r` and shifted, each to the length of `r` (`shl`'s limbs), and the row of
sums or of differences. -/
def combined (w R X : Nat) (op : Op) (r x : List Nat) : List Nat :=
  let u := (shl w R r).1
  let v := (shl w X (x ++ List.replicate (r.length - x.length) 0)).1
  match op with
  | .plus => (row (carryingAdd (2 ^ w)) false u v).1
  | .minus => (row (borrowingSub (2 ^ w)) false u v).1
  | .less => (row (borrowingSub (2 ^ w)) false v u).1

/-- What `combined` gives as a number: `±r·2^R ± x·2^X`, modulo `β^n` for the `n` limbs of `r`. -/
def Op.apply : Op → Int → Int → Int
  | .plus, u, v => u + v
  | .minus, u, v => u - v
  | .less, u, v => v - u

/-- **`combined` is `r·2^R ± x·2^X`, or `x·2^X − r·2^R`,** modulo `β^n`. -/
theorem combined_right {w R X : Nat} (op : Op) (hR : R < w) (hX : X < w) {r x : List Nat} (hr : Limbs (2 ^ w) r) (hx : Limbs (2 ^ w) x)
    (hl : x.length ≤ r.length) :
    (∃ k : Int, (value (2 ^ w) (combined w R X op r x) : Int)
        = op.apply (2 ^ R * value (2 ^ w) r) (2 ^ X * value (2 ^ w) x) + k * ((2 ^ w) ^ r.length : Nat))
      ∧ (combined w R X op r x).length = r.length ∧ Limbs (2 ^ w) (combined w R X op r x) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  have px : Limbs (2 ^ w) (x ++ List.replicate (r.length - x.length) 0) := Limbs.append.2 ⟨hx, Limbs.zeros h0 _⟩
  have pl : (x ++ List.replicate (r.length - x.length) 0).length = r.length := by simp; omega
  have pv : value (2 ^ w) (x ++ List.replicate (r.length - x.length) 0) = value (2 ^ w) x := by rw [value_append, value_zeros]; simp
  obtain ⟨uv, ul, uL, _⟩ := shl_right hR hr
  obtain ⟨vv, vl, vL, _⟩ := shl_right hX px
  rw [pl, pv] at vv
  rw [pl] at vl
  simp only [combined]
  generalize shl w R r = u at *
  generalize shl w X (x ++ List.replicate (r.length - x.length) 0) = v at *
  cases op
  · obtain ⟨sv, sl, sL⟩ := row_add (β := 2 ^ w) false (by omega) uL vL
    rw [ul] at sv
    generalize (2 ^ w) ^ r.length = N at *
    refine ⟨⟨-(row (carryingAdd (2 ^ w)) false u.1 v.1).2.toNat - u.2 - v.2, ?_⟩, by rw [sl, ul], sL⟩
    simp only [Op.apply, Bool.toNat_false, Nat.add_zero] at sv ⊢
    have uv' : (value (2 ^ w) u.1 : Int) + N * u.2 = value (2 ^ w) r * 2 ^ R := by exact_mod_cast uv
    have vv' : (value (2 ^ w) v.1 : Int) + N * v.2 = value (2 ^ w) x * 2 ^ X := by exact_mod_cast vv
    have sv' : (value (2 ^ w) (row (carryingAdd (2 ^ w)) false u.1 v.1).1 : Int) + N * (row (carryingAdd (2 ^ w)) false u.1 v.1).2.toNat
        = value (2 ^ w) u.1 + value (2 ^ w) v.1 := by exact_mod_cast sv
    grind
  · obtain ⟨sv, sl, sL⟩ := row_sub (β := 2 ^ w) false (by omega) uL vL
    rw [ul] at sv
    generalize (2 ^ w) ^ r.length = N at *
    refine ⟨⟨(row (borrowingSub (2 ^ w)) false u.1 v.1).2.toNat - u.2 + v.2, ?_⟩, by rw [sl, ul], sL⟩
    simp only [Op.apply, Bool.toNat_false, Nat.add_zero] at sv ⊢
    have uv' : (value (2 ^ w) u.1 : Int) + N * u.2 = value (2 ^ w) r * 2 ^ R := by exact_mod_cast uv
    have vv' : (value (2 ^ w) v.1 : Int) + N * v.2 = value (2 ^ w) x * 2 ^ X := by exact_mod_cast vv
    have sv' : (value (2 ^ w) (row (borrowingSub (2 ^ w)) false u.1 v.1).1 : Int) + value (2 ^ w) v.1
        = value (2 ^ w) u.1 + N * (row (borrowingSub (2 ^ w)) false u.1 v.1).2.toNat := by exact_mod_cast sv
    grind
  · obtain ⟨sv, sl, sL⟩ := row_sub (β := 2 ^ w) false (by omega) vL uL
    rw [vl] at sv
    generalize (2 ^ w) ^ r.length = N at *
    refine ⟨⟨(row (borrowingSub (2 ^ w)) false v.1 u.1).2.toNat - v.2 + u.2, ?_⟩, by rw [sl, vl], sL⟩
    simp only [Op.apply, Bool.toNat_false, Nat.add_zero] at sv ⊢
    have uv' : (value (2 ^ w) u.1 : Int) + N * u.2 = value (2 ^ w) r * 2 ^ R := by exact_mod_cast uv
    have vv' : (value (2 ^ w) v.1 : Int) + N * v.2 = value (2 ^ w) x * 2 ^ X := by exact_mod_cast vv
    have sv' : (value (2 ^ w) (row (borrowingSub (2 ^ w)) false v.1 u.1).1 : Int) + value (2 ^ w) u.1
        = value (2 ^ w) v.1 + N * (row (borrowingSub (2 ^ w)) false v.1 u.1).2.toNat := by exact_mod_cast sv
    grind

/-! ## An exact quotient by a divisor of `β − 1`: `exact` -/

/-- `exact`'s loop, on the limbs of the number shifted: each limb of the quotient is what's `left` less the low half of the limb's product with `times`; what's
left after it is less the product's two halves, and less one where the low half was above it. -/
def dbm (β times : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | left, y :: ys =>
    let low := y * times % β
    let high := y * times / β
    (left + β - low) % β :: dbm β times ((left + 2 * β - (low + high) % β - (if left < low then 1 else 0)) % β) ys

/-- `exact::<S, D>`: the number shifted down by `S` bits (`shr`), and for a `D` other than 1 the quotient by `D` from the lowest limb up, with
`times = (β − 1) / D`. -/
def exact (w S D : Nat) (x : List Nat) : List Nat :=
  if D = 1 then shr w S x else dbm (2 ^ w) ((2 ^ w - 1) / D) 0 (shr w S x)

/-- A multiple of `β` between `−2β` and `β` is `0` or `−β`. -/
theorem small_multiple {β X L : Int} (hβ : 0 < β) (h : L = β * X) (lo : -2 * β < L) (hi : L < β) : X = 0 ∨ X = -1 := by
  rcases Int.lt_or_le X (-1) with c | c
  · have : β * X ≤ β * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rcases Int.lt_or_le X 1 with d | d
    · omega
    · have : β * 1 ≤ β * X := Int.mul_le_mul_of_nonneg_left d (by omega)
      omega

/-- The step of `dbm_right`, in numbers: where `e + D·q = y + β·e'`, the limb is `q` and what's left next is `times·e'`. -/
theorem dbm_step {β D times e e' q y : Nat} (hD : D * times = β - 1) (hβ : 1 < β) (he : e < D) (he' : e' < D) (hq : q < β)
    (h : e + D * q = y + β * e') :
    (times * e + β - y * times % β) % β = q
      ∧ (times * e + 2 * β - (y * times % β + y * times / β) % β - (if times * e < y * times % β then 1 else 0)) % β = times * e' := by
  have h0 : 0 < β := by omega
  -- `times·e` and `times·e'` are below `β`
  have below {f : Nat} (hf : f < D) : times * f < β := by
    have := Nat.mul_le_mul_left times (show f + 1 ≤ D by omega)
    rw [Nat.mul_succ, Nat.mul_comm times D, hD] at this; omega
  have te := below he
  have te' := below he'
  have dm := Nat.div_add_mod (y * times) β
  have ml := Nat.mod_lt (y * times) h0
  generalize hlow : y * times % β = low at *
  generalize hhigh : y * times / β = high at *
  -- times·(e + D·q) = times·(y + β·e'), and times·D = β − 1
  have key : (times * e : Int) - low - q = β * (high + times * e' - q) := by
    have h' : ((times * (e + D * q) : Nat) : Int) = ((times * (y + β * e')) : Nat) := by rw [h]
    have d' : ((D * times : Nat) : Int) = (β : Int) - 1 := by rw [hD]; omega
    have m' : ((β * high + low : Nat) : Int) = ((y * times : Nat) : Int) := by rw [dm]
    push_cast at h' d' m'
    grind
  generalize hX : (high + times * e' - q : Int) = X at key
  have te0 : (0 : Int) ≤ times * e := by omega
  rcases small_multiple (by omega : (0 : Int) < β) key (by omega) (by omega) with c | c
  · -- no borrow: `q = times·e − low`, and `times·e' = q − high`
    subst c
    have nb : ¬ times * e < low := by omega
    have qv : times * e + β - low = q + β := by omega
    refine ⟨by rw [qv, Nat.add_mod_right, Nat.mod_eq_of_lt hq], ?_⟩
    simp only [nb, ite_false, Nat.sub_zero]
    by_cases s : low + high < β
    · have : times * e + 2 * β - (low + high) % β = times * e' + β * 2 := by rw [Nat.mod_eq_of_lt s]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt te']
    · have m : (low + high) % β = low + high - β := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have : times * e + 2 * β - (low + high) % β = times * e' + β * 3 := by rw [m]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt te']
  · -- a borrow: `q = times·e − low + β`, and `times·e' = q − high − 1`
    subst c
    have b : times * e < low := by omega
    have qv : times * e + β - low = q := by omega
    refine ⟨by rw [qv, Nat.mod_eq_of_lt hq], ?_⟩
    simp only [b, ite_true]
    by_cases s : low + high < β
    · have : times * e + 2 * β - (low + high) % β - 1 = times * e' + β * 1 := by rw [Nat.mod_eq_of_lt s]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt te']
    · have m : (low + high) % β = low + high - β := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have : times * e + 2 * β - (low + high) % β - 1 = times * e' + β * 2 := by rw [m]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt te']

theorem dbm_right {β D times : Nat} (hD : D * times = β - 1) (hβ : 1 < β) :
    ∀ (ys : List Nat) (e Q : Nat), Limbs β ys → e < D → e + D * Q = value β ys →
      value β (dbm β times (times * e) ys) = Q ∧ (dbm β times (times * e) ys).length = ys.length ∧ Limbs β (dbm β times (times * e) ys) := by
  have h0 : 0 < β := by omega
  intro ys
  induction ys with
  | nil =>
    intro e Q _ he h
    simp only [value] at h
    have : Q = 0 := by
      rcases Nat.eq_zero_or_pos Q with q | q
      · exact q
      · have := Nat.mul_le_mul_left D q; omega
    exact ⟨by simp [dbm, value, this], rfl, .nil⟩
  | cons y ys ih =>
    intro e Q hL he h
    obtain ⟨ly, lys⟩ := Limbs.cons.1 hL
    have dq := Nat.div_add_mod Q β
    generalize hq : Q % β = q at dq
    generalize hQ : Q / β = Q' at dq
    have lq : q < β := hq ▸ Nat.mod_lt Q h0
    simp only [value] at h
    -- what's left of the next limb: `e + D·q = y + β·e'`
    have whole : (e : Int) + D * q - y = β * ((value β ys : Int) - D * Q') := by
      have : ((e + D * (β * Q' + q) : Nat) : Int) = ((y + β * value β ys : Nat) : Int) := by rw [dq, h]
      push_cast at this; grind
    generalize hX : ((value β ys : Int) - D * Q') = X at whole
    have X0 : 0 ≤ X := by
      apply Decidable.byContradiction; intro c
      have : (β : Int) * X ≤ β * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have : (0 : Int) ≤ D * q := Int.mul_nonneg (by omega) (by omega)
      omega
    obtain ⟨e', rfl⟩ : ∃ e' : Nat, X = e' := ⟨X.toNat, by omega⟩
    have step : e + D * q = y + β * e' := by have := whole; push_cast at this ⊢; omega
    have he' : e' < D := by
      apply Decidable.byContradiction; intro c
      have : β * D ≤ β * e' := Nat.mul_le_mul_left β (by omega)
      have : D * q ≤ D * (β - 1) := Nat.mul_le_mul_left D (by omega)
      have : D * (β - 1) + D = β * D := by rw [Nat.mul_sub_one, Nat.mul_comm β D]; have := Nat.mul_le_mul_left D (show 1 ≤ β by omega); omega
      omega
    obtain ⟨d1, d2⟩ := dbm_step hD hβ he he' lq step
    have rest : e' + D * Q' = value β ys := by omega
    obtain ⟨v, l, L⟩ := ih e' Q' lys he' rest
    simp only [dbm]
    rw [d1, d2]
    refine ⟨?_, by simp [l], Limbs.cons.2 ⟨lq, L⟩⟩
    simp only [value, v]
    omega

/-- **`exact` is the exact quotient,** of a multiple of `2^S·D` by it, for a `D` that divides `β − 1`. -/
theorem exact_right {w S D Q : Nat} (hS : S < w) (hD : D ∣ 2 ^ w - 1) (hD0 : 0 < D) {x : List Nat} (hx : Limbs (2 ^ w) x)
    (h : value (2 ^ w) x = 2 ^ S * D * Q) :
    value (2 ^ w) (exact w S D x) = Q ∧ (exact w S D x).length = x.length ∧ Limbs (2 ^ w) (exact w S D x) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨sv, sl, sL⟩ := shr_right hS hx
  rw [h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos S)] at sv
  simp only [exact]
  split
  · rename_i e
    subst e
    exact ⟨by rw [sv, Nat.one_mul], sl, sL⟩
  · obtain ⟨t, ht⟩ := hD
    have times : D * ((2 ^ w - 1) / D) = 2 ^ w - 1 := by rw [ht, Nat.mul_div_cancel_left _ hD0]
    obtain ⟨v, l, L⟩ := dbm_right times h1 (shr w S x) 0 Q sL hD0 (by rw [sv]; omega)
    rw [Nat.mul_zero] at v l L
    exact ⟨v, by rw [l, sl], L⟩

/-! ## A value that may be below 0, as its sign and absolute value: `sign` -/

/-- `sign`: whether the highest bit is set, and then the negation (`negate`). -/
def sign (w : Nat) (x : List Nat) : List Nat × Bool :=
  if (x.getLastD 0) / 2 ^ (w - 1) = 1 then (negate (2 ^ w) x, true) else (x, false)

/-- The highest bit of a number's highest limb is set where the number is at least half of `β^n`. -/
theorem top_bit {w : Nat} (hw : 0 < w) {x : List Nat} (hx : Limbs (2 ^ w) x) (ne : x ≠ []) :
    (x.getLastD 0) / 2 ^ (w - 1) = 1 ↔ (2 ^ w) ^ x.length ≤ 2 * value (2 ^ w) x := by
  obtain ⟨ys, y, rfl⟩ : ∃ ys y, x = ys ++ [y] := ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
  have ly : y < 2 ^ w := hx y (by simp)
  have lys : Limbs (2 ^ w) ys := fun z hz => hx z (by simp [hz])
  have vys := value_lt lys
  rw [List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some, value_append]
  simp only [value, Nat.mul_zero, Nat.add_zero, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  rw [Nat.pow_succ]
  generalize (2 ^ w) ^ ys.length = P at *
  generalize value (2 ^ w) ys = V at *
  have e : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h2 : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  rw [e] at ly ⊢
  generalize 2 ^ (w - 1) = H at *
  have Ppos : 0 < P := by omega
  have pp : P * (2 * H) = 2 * (P * H) := by grind
  constructor
  · intro t
    have : H ≤ y := by
      apply Decidable.byContradiction; intro c
      rw [Nat.div_eq_of_lt (by omega)] at t; omega
    have : P * H ≤ P * y := Nat.mul_le_mul_left P this
    omega
  · intro t
    apply Decidable.byContradiction; intro c
    have : y < H := by
      apply Decidable.byContradiction; intro d
      have : 1 ≤ y / H := (Nat.le_div_iff_mul_le h2).2 (by omega)
      have : y / H < 2 := by rw [Nat.div_lt_iff_lt_mul h2]; omega
      omega
    have : P * (y + 1) ≤ P * H := Nat.mul_le_mul_left P this
    rw [Nat.mul_succ] at this
    omega

/-- **`sign` is the sign and the absolute value** of a value that is less than half of `β^n` away from 0. -/
theorem sign_right {w : Nat} (hw : 0 < w) {x : List Nat} (hx : Limbs (2 ^ w) x) (ne : x ≠ []) {v : Int}
    (hv : ∃ k : Int, (value (2 ^ w) x : Int) = v + k * ((2 ^ w) ^ x.length : Nat))
    (small : -(((2 ^ w) ^ x.length : Nat) : Int) ≤ 2 * v ∧ 2 * v < (((2 ^ w) ^ x.length : Nat) : Int)) :
    (value (2 ^ w) (sign w x).1 : Int) = (if v < 0 then -v else v) ∧ (sign w x).2 = decide (v < 0)
      ∧ (sign w x).1.length = x.length ∧ Limbs (2 ^ w) (sign w x).1 := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨k, hv⟩ := hv
  have lt := value_lt hx
  have half := top_bit hw hx ne
  have half : (x.getLastD 0) / 2 ^ (w - 1) = 1 ↔ (((2 ^ w) ^ x.length : Nat) : Int) ≤ 2 * value (2 ^ w) x := by
    rw [half]; omega
  obtain ⟨nv, nl, nL⟩ := negate_right h1 hx
  generalize ((2 ^ w) ^ x.length : Nat) = N at *
  simp only [sign]
  split
  · rename_i t
    have big := half.1 t
    -- the value is `v + β^n`, so `v` is below 0
    have k1 : k = 1 := by
      have : (0 : Int) ≤ value (2 ^ w) x := by omega
      rcases Int.lt_or_le k 1 with c | c
      · have : k ≤ 0 := by omega
        have : k * (N : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg this (by omega)
        omega
      · rcases Int.lt_or_le 1 k with d | d
        · have : 2 * (N : Int) ≤ k * N := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        · omega
    subst k1
    refine ⟨?_, by simp; omega, nl, nL⟩
    rw [nv]
    have vp : 0 < value (2 ^ w) x := by omega
    have : (N - value (2 ^ w) x) % N = N - value (2 ^ w) x := Nat.mod_eq_of_lt (by omega)
    rw [this]
    simp only [show v < 0 by omega, ite_true]
    omega
  · rename_i t
    have small' : 2 * (value (2 ^ w) x : Int) < N := by
      apply Decidable.byContradiction; intro c; exact t (half.2 (by omega))
    have k0 : k = 0 := by
      rcases Int.lt_or_le k 0 with c | c
      · have : k * (N : Int) ≤ -N := by have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (by omega : (0:Int) ≤ N); grind
        omega
      · rcases Int.lt_or_le 0 k with d | d
        · have : (N : Int) ≤ k * N := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (by omega : (0:Int) ≤ N); grind
          omega
        · omega
    subst k0
    refine ⟨?_, by simp; omega, rfl, hx⟩
    simp only [show ¬ v < 0 by omega, ite_false]
    omega

/-! ## The steps that find a product's coefficients -/

/-- A linear form in the coefficients `c₀, c₁, …`: one integer for each. -/
abbrev Form := List Int

/-- Its value at `c`. -/
def Form.eval : Form → List Nat → Int
  | f :: fs, x :: xs => f * x + Form.eval fs xs
  | _, _ => 0

def Form.plus : Form → Form → Form
  | f :: fs, g :: gs => (f + g) :: Form.plus fs gs
  | _, _ => []

def Form.times (k : Int) (F : Form) : Form := F.map (k * ·)

theorem Form.eval_plus (F G : Form) (c : List Nat) (h : F.length = G.length) : (F.plus G).eval c = F.eval c + G.eval c := by
  induction F generalizing G c with
  | nil => cases G <;> simp_all [Form.plus, Form.eval]
  | cons f fs ih => cases G with
    | nil => simp at h
    | cons g gs => cases c with
      | nil => simp [Form.plus, Form.eval]
      | cons x xs => simp only [Form.plus, Form.eval]; rw [ih gs xs (by simpa using h)]; grind

theorem Form.eval_times (k : Int) (F : Form) (c : List Nat) : (F.times k).eval c = k * F.eval c := by
  induction F generalizing c with
  | nil => simp [Form.times, Form.eval]
  | cons f fs ih => cases c with
    | nil => simp [Form.times, Form.eval]
    | cons x xs =>
      have := ih xs
      simp only [Form.times, List.map_cons, Form.eval] at this ⊢
      rw [this]; grind

theorem Form.plus_length (F G : Form) (h : F.length = G.length) : (F.plus G).length = F.length := by
  induction F generalizing G with
  | nil => simp [Form.plus]
  | cons f fs ih => cases G with
    | nil => simp at h
    | cons g gs => simp [Form.plus, ih gs (by simpa using h)]

/-- What `combined`'s operation makes of two forms. -/
def Op.form : Op → Form → Form → Form
  | .plus, F, G => F.plus G
  | .minus, F, G => F.plus (G.times (-1))
  | .less, F, G => G.plus (F.times (-1))

/-- A step on the working numbers, of `L` limbs each (numbered from 0 to `n − 1`), and others that are only read (numbered from `n` on): `r` is the one
written, a working one, and `x` the one read beside it. -/
inductive Step where
  | add (r x : Nat)
  | sub (r x : Nat)
  | comb (r x : Nat) (R X : Nat) (op : Op)
  | exact (r : Nat) (S D : Nat)
  | addMul (r x : Nat) (c : Nat)
  | odd (r : Nat) (D : Nat)
  | subMul (r x : Nat) (c : Nat)
  deriving Repr

/-- How many pairs of limbs `from_below_by_limb` takes at a time, for so many limbs. -/
def oddPairs (k : Nat) : Nat := if 4 ≤ k then k / 2 else 0

/-- What a step does to the limbs, as the code does it. -/
def Step.exec (w : Nat) (b : List (List Nat)) : Step → List (List Nat)
  | .add r x => b.set r (sum (2 ^ w) (b.getD r []) (b.getD x [])).1
  | .sub r x => b.set r (difference (2 ^ w) (b.getD r []) (b.getD x [])).1
  | .comb r x R X op => b.set r (combined w R X op (b.getD r []) (b.getD x []))
  | .exact r S D => b.set r (BigNumbers.exact w S D (b.getD r []))
  | .addMul r x c => b.set r (BigNumbers.addMul (2 ^ w) [c] [0] (b.getD r []) (b.getD x [])).1
  | .odd r D => b.set r (belowByLimb (2 ^ w) (oddPairs (b.getD r []).length) (b.getD r []) D)
  | .subMul r x c => b.set r (BigNumbers.subMul (2 ^ w) (b.getD r []) (b.getD x []) c).1

/-- What a program does to the limbs. -/
def exec (w : Nat) (b : List (List Nat)) (steps : List Step) : List (List Nat) := steps.foldl (Step.exec w) b

/-- What a step does to the forms, where it can be done: `n` working numbers, of limbs below `2^w`; an exact quotient asks for a form of which every
integer is above 0 or 0 and a multiple of `2^S·D`, whose sum is below `room` (so that its value is below `β^L`, `c` being below `β^L / room`). -/
def Step.run (w n room : Nat) (F : List Form) : Step → Option (List Form)
  | .add r x => if r < n ∧ r ≠ x ∧ x < F.length then some (F.set r ((F.getD r []).plus (F.getD x []))) else none
  | .sub r x => if r < n ∧ r ≠ x ∧ x < F.length then some (F.set r ((F.getD r []).plus ((F.getD x []).times (-1)))) else none
  | .comb r x R X op =>
    if r < n ∧ r ≠ x ∧ x < F.length ∧ R < w ∧ X < w then
      some (F.set r (op.form ((F.getD r []).times (2 ^ R)) ((F.getD x []).times (2 ^ X)))) else none
  | .exact r S D =>
    let d : Int := 2 ^ S * D
    if r < n ∧ S < w ∧ 0 < D ∧ D ∣ 2 ^ w - 1 ∧ (F.getD r []).all (fun f => 0 ≤ f ∧ f % d = 0) ∧ ((F.getD r []).map Int.toNat).sum < room then
      some (F.set r ((F.getD r []).map (· / d))) else none
  | .addMul r x c => if r < n ∧ r ≠ x ∧ x < n ∧ c < 2 ^ w then some (F.set r ((F.getD r []).plus ((F.getD x []).times c))) else none
  | .odd r D =>
    if r < n ∧ D % 2 = 1 ∧ D < 2 ^ w ∧ (F.getD r []).all (fun f => f % D = 0) then some (F.set r ((F.getD r []).map (· / (D : Int)))) else none
  | .subMul r x c => if r < n ∧ r ≠ x ∧ x < n ∧ c < 2 ^ w then some (F.set r ((F.getD r []).plus ((F.getD x []).times (-c)))) else none

/-- What a program does to the forms, where it can be done. -/
def run (w n room : Nat) (F : List Form) : List Step → Option (List Form)
  | [] => some F
  | s :: ss => match s.run w n room F with
    | some F => run w n room F ss
    | none => none

theorem getD_set_self {α : Type} {l : List α} {i : Nat} {v d : α} (h : i < l.length) : (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne {α : Type} {l : List α} {i j : Nat} {v d : α} (h : i ≠ j) : (l.set i v).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, h]

/-- What the limbs `b` are for the forms `F`, at the coefficients `c`: the working numbers have `L` limbs each and are their forms' values modulo `β^L`;
the others are their forms' values, of `L` limbs or fewer. -/
structure Holds (w n L : Nat) (c : List Nat) (b : List (List Nat)) (F : List Form) : Prop where
  len : b.length = F.length
  enough : n ≤ b.length
  forms : ∀ i, i < F.length → (F.getD i []).length = c.length
  limbs : ∀ i, i < b.length → Limbs (2 ^ w) (b.getD i [])
  working : ∀ i, i < n → (b.getD i []).length = L ∧ ∃ k : Int, (value (2 ^ w) (b.getD i []) : Int) = (F.getD i []).eval c + k * ((2 ^ w) ^ L : Nat)
  read : ∀ i, n ≤ i → i < b.length → (b.getD i []).length ≤ L ∧ (value (2 ^ w) (b.getD i []) : Int) = (F.getD i []).eval c

/-- Where the number read beside a step is one of `b`, it is its form's value modulo `β^L`, and it has at most `L` limbs. -/
theorem Holds.operand {w n L : Nat} {c : List Nat} {b : List (List Nat)} {F : List Form} (h : Holds w n L c b F) {x : Nat} (hx : x < b.length) :
    (b.getD x []).length ≤ L ∧ ∃ k : Int, (value (2 ^ w) (b.getD x []) : Int) = (F.getD x []).eval c + k * ((2 ^ w) ^ L : Nat) := by
  by_cases xn : x < n
  · obtain ⟨l, k, v⟩ := h.working x xn
    exact ⟨by omega, k, v⟩
  · obtain ⟨l, v⟩ := h.read x (by omega) hx
    exact ⟨l, 0, by rw [v]; simp⟩

/-- A step that writes `v` into the working number `r`, of `L` limbs, that is the value of the form `G` modulo `β^L`, keeps what's said of all. -/
theorem Holds.set {w n L : Nat} {c : List Nat} {b : List (List Nat)} {F : List Form} (h : Holds w n L c b F) {r : Nat} (hr : r < n)
    {v : List Nat} {G : Form} (vl : v.length = L) (vL : Limbs (2 ^ w) v) (Gl : G.length = c.length)
    (vv : ∃ k : Int, (value (2 ^ w) v : Int) = G.eval c + k * ((2 ^ w) ^ L : Nat)) : Holds w n L c (b.set r v) (F.set r G) := by
  have rb : r < b.length := by have := h.enough; omega
  have rF : r < F.length := by rw [← h.len]; exact rb
  refine ⟨by simp [h.len], by simp [h.enough], ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases e : r = i
    · subst e; rw [getD_set_self rF]; exact Gl
    · rw [getD_set_ne e]; exact h.forms i (by simpa using hi)
  · intro i hi
    by_cases e : r = i
    · subst e; rw [getD_set_self rb]; exact vL
    · rw [getD_set_ne e]; exact h.limbs i (by simpa using hi)
  · intro i hi
    by_cases e : r = i
    · subst e; rw [getD_set_self rb, getD_set_self rF]; exact ⟨vl, vv⟩
    · rw [getD_set_ne e, getD_set_ne e]; exact h.working i hi
  · intro i hi hb
    have e : r ≠ i := by omega
    rw [getD_set_ne e, getD_set_ne e]; exact h.read i hi (by simpa using hb)

/-- The value of a form of integers above 0 or 0, at numbers below `cap`, is below `cap` times their sum. -/
theorem Form.eval_bounds {F : Form} {c : List Nat} {cap : Nat} (hl : F.length = c.length) (pos : F.all (fun f => 0 ≤ f) = true)
    (hc : ∀ x ∈ c, x < cap) : 0 ≤ F.eval c ∧ F.eval c ≤ cap * (F.map Int.toNat).sum := by
  induction F generalizing c with
  | nil => simp [Form.eval]
  | cons f fs ih => cases c with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at pos
      obtain ⟨⟨a, b⟩, _⟩ : (0 ≤ f ∧ True) ∧ True := ⟨⟨pos.1, trivial⟩, trivial⟩
      obtain ⟨l, u⟩ := ih (c := xs) (by simpa using hl) pos.2 (fun y hy => hc y (by simp [hy]))
      have hx : x < cap := hc x (by simp)
      simp only [Form.eval, List.map_cons, List.sum_cons]
      have : f * (x : Int) ≤ f * cap := Int.mul_le_mul_of_nonneg_left (by omega) a
      have : (0 : Int) ≤ f * x := Int.mul_nonneg a (by omega)
      have tf : ((f.toNat : Nat) : Int) = f := Int.toNat_of_nonneg a
      push_cast
      rw [tf]
      grind

/-- The value of a form whose integers are all multiples of `d`, divided by `d`. -/
theorem Form.eval_div {F : Form} {c : List Nat} {d : Int} (hd : F.all (fun f => f % d = 0) = true) :
    F.eval c = d * Form.eval (F.map (· / d)) c := by
  induction F generalizing c with
  | nil => simp [Form.eval]
  | cons f fs ih => cases c with
    | nil => simp [Form.eval]
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
      have := ih (c := xs) hd.2
      simp only [Form.eval, List.map_cons]
      rw [this]
      have : f = d * (f / d) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd.1)).symm
      conv => lhs; rw [this]
      grind

/-- An odd factor of both sides goes away modulo a power of 2. -/
theorem odd_mod {n D a : Nat} {X : Int} (odd : D % 2 = 1) (ha : a < 2 ^ n) (h : ∃ c : Int, (a * D : Int) = X * D + 2 ^ n * c) :
    ∃ c : Int, (a : Int) = X + c * (2 ^ n : Nat) := by
  obtain ⟨c, h⟩ := h
  have P : (0 : Int) < (2 : Int) ^ n := by have := Nat.two_pow_pos n; exact_mod_cast this
  have m0 := Int.emod_nonneg X (Int.ne_of_gt P)
  have m1 := Int.emod_lt_of_pos X P
  have dm := Int.mul_ediv_add_emod X ((2 : Int) ^ n)
  generalize X % (2 : Int) ^ n = r at m0 m1 dm
  generalize X / (2 : Int) ^ n = t at dm
  obtain ⟨b, rfl⟩ : ∃ b : Nat, r = b := ⟨r.toNat, by omega⟩
  have hb : b < 2 ^ n := by
    have : ((b : Nat) : Int) < ((2 ^ n : Nat) : Int) := by push_cast; exact m1
    exact_mod_cast this
  have e := odd_cancel (n := n) (a := a) (b := b) (D := D) odd ⟨c + t * D, by rw [h, ← dm]; grind⟩ ha
  rw [Nat.mod_eq_of_lt hb] at e
  exact ⟨-t, by rw [e, ← dm]; push_cast; grind⟩

/-- **A step that can be done on the forms keeps what's said of the limbs,** at coefficients below `cap`. -/
theorem Step.exec_right {w n L room cap : Nat} (hw : 0 < w) (hw' : w ≤ 96) {c : List Nat} (hc : ∀ x ∈ c, x < cap) (hcap : cap * room ≤ (2 ^ w) ^ L)
    {b : List (List Nat)} {F F' : List Form} (h : Holds w n L c b F) (s : Step) (hs : s.run w n room F = some F') :
    Holds w n L c (s.exec w b) F' := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  -- the forms of `r` and `x`, and their numbers
  have form {i : Nat} (hi : i < F.length) := h.forms i hi
  cases s with
  | add r x =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, ne, xF⟩ := c'
    subst hs
    have xb : x < b.length := by rw [h.len]; exact xF
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    obtain ⟨xl, kx, vx⟩ := h.operand xb
    have rb : r < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    obtain ⟨sv, sl, sL⟩ := sum_right h1 (by omega) (h.limbs r rb) (h.limbs x xb)
    rw [rl] at sv sl
    refine h.set rn sl sL (by rw [Form.plus_length _ _ (by rw [form rF, form xF]), form rF]) ?_
    refine ⟨kr + kx - (sum (2 ^ w) (b.getD r []) (b.getD x [])).2.toNat, ?_⟩
    rw [Form.eval_plus _ _ _ (by rw [form rF, form xF])]
    have sv' : (value (2 ^ w) (sum (2 ^ w) (b.getD r []) (b.getD x [])).1 : Int) + ((2 ^ w) ^ L : Nat) * (sum (2 ^ w) (b.getD r []) (b.getD x [])).2.toNat
        = value (2 ^ w) (b.getD r []) + value (2 ^ w) (b.getD x []) := by exact_mod_cast sv
    grind
  | sub r x =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, ne, xF⟩ := c'
    subst hs
    have xb : x < b.length := by rw [h.len]; exact xF
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    obtain ⟨xl, kx, vx⟩ := h.operand xb
    have rb : r < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    obtain ⟨sv, sl, sL⟩ := difference_right h1 (by omega) (h.limbs r rb) (h.limbs x xb)
    rw [rl] at sv sl
    have xt : ((F.getD x []).times (-1)).length = (F.getD r []).length := by rw [Form.times, List.length_map, form xF, form rF]
    refine h.set rn sl sL (by rw [Form.plus_length _ _ xt.symm, form rF]) ?_
    refine ⟨kr - kx + (difference (2 ^ w) (b.getD r []) (b.getD x [])).2.toNat, ?_⟩
    rw [Form.eval_plus _ _ _ xt.symm, Form.eval_times]
    have sv' : (value (2 ^ w) (difference (2 ^ w) (b.getD r []) (b.getD x [])).1 : Int) + value (2 ^ w) (b.getD x [])
        = value (2 ^ w) (b.getD r []) + ((2 ^ w) ^ L : Nat) * (difference (2 ^ w) (b.getD r []) (b.getD x [])).2.toNat := by exact_mod_cast sv
    grind
  | comb r x R X op =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, ne, xF, hR, hX⟩ := c'
    subst hs
    have xb : x < b.length := by rw [h.len]; exact xF
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    obtain ⟨xl, kx, vx⟩ := h.operand xb
    have rb : r < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    obtain ⟨⟨k, cv⟩, cl, cL⟩ := combined_right op hR hX (h.limbs r rb) (h.limbs x xb) (by omega)
    rw [rl] at cv cl
    have rt : ((F.getD r []).times (2 ^ R)).length = c.length := by rw [Form.times, List.length_map, form rF]
    have xt : ((F.getD x []).times (2 ^ X)).length = c.length := by rw [Form.times, List.length_map, form xF]
    have rt' : ((F.getD r []).times (2 ^ R) |>.times (-1)).length = c.length := by rw [Form.times, Form.times, List.length_map, List.length_map, form rF]
    have xt' : ((F.getD x []).times (2 ^ X) |>.times (-1)).length = c.length := by rw [Form.times, Form.times, List.length_map, List.length_map, form xF]
    cases op
    · refine h.set rn cl cL (by simp only [Op.form]; rw [Form.plus_length _ _ (by rw [rt, xt]), rt]) ⟨k + 2 ^ R * kr + 2 ^ X * kx, ?_⟩
      simp only [Op.form, Op.apply] at cv ⊢
      rw [Form.eval_plus _ _ _ (by rw [rt, xt]), Form.eval_times, Form.eval_times, cv, vr, vx]
      grind
    · refine h.set rn cl cL (by simp only [Op.form]; rw [Form.plus_length _ _ (by rw [rt, xt']), rt]) ⟨k + 2 ^ R * kr - 2 ^ X * kx, ?_⟩
      simp only [Op.form, Op.apply] at cv ⊢
      rw [Form.eval_plus _ _ _ (by rw [rt, xt']), Form.eval_times, Form.eval_times, Form.eval_times, cv, vr, vx]
      grind
    · refine h.set rn cl cL (by simp only [Op.form]; rw [Form.plus_length _ _ (by rw [xt, rt']), xt]) ⟨k - 2 ^ R * kr + 2 ^ X * kx, ?_⟩
      simp only [Op.form, Op.apply] at cv ⊢
      rw [Form.eval_plus _ _ _ (by rw [xt, rt']), Form.eval_times, Form.eval_times, Form.eval_times, cv, vr, vx]
      grind
  | exact r S D =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, hS, hD0, hD, all, small⟩ := c'
    subst hs
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    have rb : r < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    have pos : (F.getD r []).all (fun f => 0 ≤ f) = true := by
      rw [List.all_eq_true] at all ⊢; intro f hf; have := all f hf; simp at this ⊢; exact this.1
    have mul : (F.getD r []).all (fun f => f % (2 ^ S * D : Int) = 0) = true := by
      rw [List.all_eq_true] at all ⊢; intro f hf; have := all f hf; simp at this ⊢; exact this.2
    obtain ⟨lo, hi⟩ := Form.eval_bounds (form rF) pos hc
    -- the number is the form's value, for that is between 0 and `β^L`
    have below : (F.getD r []).eval c < ((2 ^ w) ^ L : Nat) := by
      have P : 0 < (2 ^ w) ^ L := Nat.pow_pos h0
      have le : cap * ((F.getD r []).map Int.toNat).sum ≤ (2 ^ w) ^ L - 1 := by
        rcases Nat.eq_zero_or_pos cap with z | z
        · rw [z, Nat.zero_mul]; omega
        · have := Nat.mul_le_mul_left cap (show ((F.getD r []).map Int.toNat).sum + 1 ≤ room by omega)
          rw [Nat.mul_succ] at this; omega
      have : ((cap * ((F.getD r []).map Int.toNat).sum : Nat) : Int) ≤ (((2 ^ w) ^ L - 1 : Nat) : Int) := by exact_mod_cast le
      have e : (((2 ^ w) ^ L - 1 : Nat) : Int) = ((2 ^ w) ^ L : Nat) - 1 := by omega
      rw [e] at this
      push_cast at this hi
      omega
    have vlt := value_lt (h.limbs r rb)
    rw [rl] at vlt
    have kr0 : kr = 0 := by
      have : (value (2 ^ w) (b.getD r []) : Int) < ((2 ^ w) ^ L : Nat) := by exact_mod_cast vlt
      rcases Int.lt_or_le kr 0 with c1 | c1
      · have : kr * (((2 ^ w) ^ L : Nat) : Int) ≤ -(((2 ^ w) ^ L : Nat) : Int) :=
          by have := Int.mul_le_mul_of_nonneg_right (show kr ≤ -1 by omega) (by omega : (0 : Int) ≤ ((2 ^ w) ^ L : Nat)); grind
        omega
      · rcases Int.lt_or_le 0 kr with c2 | c2
        · have : (((2 ^ w) ^ L : Nat) : Int) ≤ kr * ((2 ^ w) ^ L : Nat) :=
            by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ kr by omega) (by omega : (0 : Int) ≤ ((2 ^ w) ^ L : Nat)); grind
          omega
        · omega
    subst kr0
    have dv := Form.eval_div (c := c) mul
    generalize hQ : Form.eval ((F.getD r []).map (· / (2 ^ S * D : Int))) c = Q at dv
    have dpos : (0 : Int) < 2 ^ S * D := Int.mul_pos (by exact_mod_cast Nat.two_pow_pos S) (by omega)
    have Q0 : 0 ≤ Q := by
      apply Decidable.byContradiction; intro c1
      have : (2 ^ S * D : Int) * Q < 0 := Int.mul_neg_of_pos_of_neg dpos (by omega)
      omega
    have nv : value (2 ^ w) (b.getD r []) = 2 ^ S * D * Q.toNat := by
      have : ((2 ^ S * D * Q.toNat : Nat) : Int) = 2 ^ S * D * Q := by push_cast; rw [Int.toNat_of_nonneg Q0]
      omega
    obtain ⟨ev, el, eL⟩ := exact_right hS hD hD0 (h.limbs r rb) nv
    rw [rl] at el
    refine h.set rn el eL (by rw [List.length_map, form rF]) ⟨0, ?_⟩
    rw [ev, hQ, Int.toNat_of_nonneg Q0]; simp
  | addMul r x k =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, ne, xn, hk⟩ := c'
    subst hs
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    obtain ⟨xl, kx, vx⟩ := h.working x xn
    have rb : r < b.length := by have := h.enough; omega
    have xb : x < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    have xF : x < F.length := by rw [← h.len]; exact xb
    obtain ⟨av, al, _, aL, _⟩ := addMul_right (x := [k]) h0 (by simp) (Limbs.cons.2 ⟨hk, .nil⟩) (above := [0]) rfl (by rw [rl, xl])
      (Limbs.cons.2 ⟨h0, .nil⟩) (h.limbs r rb) (h.limbs x xb)
    rw [rl] at av al
    simp only [value, Nat.mul_zero, Nat.add_zero] at av
    have xt : ((F.getD x []).times k).length = (F.getD r []).length := by rw [Form.times, List.length_map, form xF, form rF]
    refine h.set rn al aL (by rw [Form.plus_length _ _ xt.symm, form rF])
      ⟨kr + k * kx - value (2 ^ w) (BigNumbers.addMul (2 ^ w) [k] [0] (b.getD r []) (b.getD x [])).2, ?_⟩
    rw [Form.eval_plus _ _ _ xt.symm, Form.eval_times]
    have av' : (value (2 ^ w) (BigNumbers.addMul (2 ^ w) [k] [0] (b.getD r []) (b.getD x [])).1 : Int)
        + ((2 ^ w) ^ L : Nat) * value (2 ^ w) (BigNumbers.addMul (2 ^ w) [k] [0] (b.getD r []) (b.getD x [])).2
        = value (2 ^ w) (b.getD r []) + value (2 ^ w) (b.getD x []) * k := by exact_mod_cast av
    grind
  | odd r D =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, hodd, hD, all⟩ := c'
    subst hs
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    have rb : r < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    have pp : 2 * oddPairs (b.getD r []).length ≤ (b.getD r []).length := by simp only [oddPairs]; split <;> omega
    obtain ⟨⟨cq, qv⟩, ql, qL⟩ := belowByLimb_right (w := w) hw' (h.limbs r rb) hD hodd pp
    have dv := Form.eval_div (c := c) (d := (D : Int)) all
    show Holds w n L c (b.set r (belowByLimb (2 ^ w) (oddPairs (b.getD r []).length) (b.getD r []) D)) _
    generalize belowByLimb (2 ^ w) (oddPairs (b.getD r []).length) (b.getD r []) D = q at *
    refine h.set rn (by rw [ql, rl]) qL (by rw [List.length_map, form rF]) ?_
    rw [rl] at qv
    have P : (2 ^ w) ^ L = 2 ^ (w * L) := by rw [← Nat.pow_mul]
    have qlt := value_lt qL
    rw [ql, rl, P] at qlt
    generalize Form.eval ((F.getD r []).map (· / (D : Int))) c = X at *
    have e1 : ((2 : Int) ^ w) ^ L = ((2 ^ (w * L) : Nat) : Int) := by push_cast; rw [← Int.pow_mul]
    have e2 : (((2 ^ w) ^ L : Nat) : Int) = ((2 ^ (w * L) : Nat) : Int) := by rw [P]
    rw [e1] at qv
    rw [e2] at vr
    obtain ⟨t, ht⟩ := odd_mod (n := w * L) (D := D) (a := value (2 ^ w) q) (X := X) hodd qlt ⟨cq + kr, by
      have e3 : ((2 : Int) ^ (w * L)) = ((2 ^ (w * L) : Nat) : Int) := by push_cast; rfl
      rw [e3, qv, vr, dv]; grind⟩
    exact ⟨t, by rw [e2]; exact ht⟩
  | subMul r x k =>
    simp only [Step.run] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    rename_i c'
    obtain ⟨rn, ne, xn, hk⟩ := c'
    subst hs
    obtain ⟨rl, kr, vr⟩ := h.working r rn
    obtain ⟨xl, kx, vx⟩ := h.working x xn
    have rb : r < b.length := by have := h.enough; omega
    have xb : x < b.length := by have := h.enough; omega
    have rF : r < F.length := by rw [← h.len]; exact rb
    have xF : x < F.length := by rw [← h.len]; exact xb
    obtain ⟨sv, sl, sL, _⟩ := subMul_right hk (by rw [rl, xl]) (h.limbs r rb) (h.limbs x xb)
    rw [rl] at sv sl
    have xt : ((F.getD x []).times (-(k : Int))).length = (F.getD r []).length := by rw [Form.times, List.length_map, form xF, form rF]
    refine h.set rn sl sL (by rw [Form.plus_length _ _ xt.symm, form rF])
      ⟨kr - k * kx + (BigNumbers.subMul (2 ^ w) (b.getD r []) (b.getD x []) k).2, ?_⟩
    rw [Form.eval_plus _ _ _ xt.symm, Form.eval_times]
    have sv' : (value (2 ^ w) (BigNumbers.subMul (2 ^ w) (b.getD r []) (b.getD x []) k).1 : Int) + value (2 ^ w) (b.getD x []) * k
        = value (2 ^ w) (b.getD r []) + ((2 ^ w) ^ L : Nat) * (BigNumbers.subMul (2 ^ w) (b.getD r []) (b.getD x []) k).2 := by exact_mod_cast sv
    grind

/-- **A program that can be done on the forms keeps what's said of the limbs.** -/
theorem exec_right {w n L room cap : Nat} (hw : 0 < w) (hw' : w ≤ 96) {c : List Nat} (hc : ∀ x ∈ c, x < cap) (hcap : cap * room ≤ (2 ^ w) ^ L) :
    ∀ (prog : List Step) {b : List (List Nat)} {F F' : List Form}, Holds w n L c b F → run w n room F prog = some F' →
      Holds w n L c (exec w b prog) F' := by
  intro prog
  induction prog with
  | nil => intro b F F' h hr; simp only [run, Option.some.injEq] at hr; subst hr; exact h
  | cons s ss ih =>
    intro b F F' h hr
    simp only [run] at hr
    split at hr
    · rename_i G e
      exact ih (Step.exec_right hw hw' hc hcap h s e) hr
    · simp at hr

/-! ## Toom-3 -/

/-- Toom-3's steps on the products at 1, −1 and 2 (numbers 0, 1, 2) and those at 0 and ∞ (3 and 4), where the one at −1 is above 0, and where it is below
(`toom3`'s first three lines take its sign): the coefficients `c1`, `c2`, `c3` come out in 0, 1, 2. -/
def toom3Steps (below : Bool) : List Step :=
  (if below then [.add 2 1, .add 0 1, .add 1 3] else [.sub 2 1, .sub 0 1, .comb 1 3 0 0 .less])
    ++ [.exact 2 0 3, .exact 0 1 1, .add 2 1, .exact 2 1 1, .comb 2 4 0 1 .minus, .comb 1 0 0 0 .less, .sub 1 4, .sub 2 0, .sub 0 2]

/-- The values of the product at 1, −1 (or its negation, `below`) and 2, and at 0 and ∞, as forms in its coefficients `c0, …, c4`. -/
def toom3Forms (below : Bool) : List Form :=
  [[1, 1, 1, 1, 1], if below then [-1, 1, -1, 1, -1] else [1, -1, 1, -1, 1], [1, 2, 4, 8, 16], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]]

/-- Toom-3's steps give the coefficients, whatever the sign of the value at −1. -/
theorem toom3Steps_right (below : Bool) :
    run 64 3 (2 ^ 128 / 4) (toom3Forms below) (toom3Steps below)
      = some [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]] := by
  cases below <;> decide

/-- `values` (Toom-3): the values at 1, −1 and 2 of `a0 + a1·t + a2·t²`, for parts `a0`, `a1` of `k` limbs and `a2` of fewer, of `k + 1` limbs each, the
one at −1 as its absolute value, and whether it's below 0: `a0 + a2` (with its carry as a limb), that less `a1` and that and `a1`, the last one and `a2`,
doubled, less `a0`. -/
def values3 (w k : Nat) (a : List Nat) : List Nat × List Nat × List Nat × Bool :=
  let a0 := a.take k
  let a1 := (a.drop k).take k
  let a2 := a.drop (2 * k)
  let s := sum (2 ^ w) a0 a2
  let one0 := s.1 ++ [s.2.toNat]
  let one := (sum (2 ^ w) one0 a1).1
  let two := combined w 1 0 .minus (sum (2 ^ w) one a2).1 a0
  let m := sign w (difference (2 ^ w) one0 a1).1
  (one, m.1, two, m.2)

/-- The three parts of a number of Toom-3, as numbers. -/
theorem thirds {β : Nat} {a : List Nat} {k : Nat} (hk : 2 * k ≤ a.length) :
    value β a = value β (a.take k) + β ^ k * value β ((a.drop k).take k) + β ^ (2 * k) * value β (a.drop (2 * k)) := by
  have c1 := value_take_drop (β := β) a k
  have c2 := value_take_drop (β := β) (a.drop k) k
  rw [List.drop_drop, show k + k = 2 * k by omega] at c2
  have l1 : (a.take k).length = k := by simp; omega
  have l2 : ((a.drop k).take k).length = k := by simp; omega
  rw [l1] at c1
  rw [l2] at c2
  rw [c1, c2, show 2 * k = k + k by omega, Nat.pow_add]
  grind

/-- **`values` gives the values at 1, −1 and 2,** the one at −1 with its sign. -/
theorem values3_right {w k : Nat} (hw : 3 ≤ w) {a : List Nat} (ha : Limbs (2 ^ w) a) (hk : 2 * k < a.length) (hk' : a.length ≤ 3 * k) :
    let v := values3 w k a
    let e := (value (2 ^ w) (a.take k) : Int) - value (2 ^ w) ((a.drop k).take k) + value (2 ^ w) (a.drop (2 * k))
    (value (2 ^ w) v.1 : Int) = value (2 ^ w) (a.take k) + value (2 ^ w) ((a.drop k).take k) + value (2 ^ w) (a.drop (2 * k))
      ∧ (value (2 ^ w) v.2.1 : Int) = (if e < 0 then -e else e) ∧ v.2.2.2 = decide (e < 0)
      ∧ (value (2 ^ w) v.2.2.1 : Int) = value (2 ^ w) (a.take k) + 2 * value (2 ^ w) ((a.drop k).take k) + 4 * value (2 ^ w) (a.drop (2 * k))
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ v.2.2.1.length = k + 1
      ∧ Limbs (2 ^ w) v.1 ∧ Limbs (2 ^ w) v.2.1 ∧ Limbs (2 ^ w) v.2.2.1 := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  simp only [values3]
  have l0 : (a.take k).length = k := by simp; omega
  have l1 : ((a.drop k).take k).length = k := by simp; omega
  have l2 : (a.drop (2 * k)).length = a.length - 2 * k := by simp
  have L0 : Limbs (2 ^ w) (a.take k) := ha.take k
  have L1 : Limbs (2 ^ w) ((a.drop k).take k) := (ha.drop k).take k
  have L2 : Limbs (2 ^ w) (a.drop (2 * k)) := ha.drop _
  have v0 := value_lt L0
  have v1 := value_lt L1
  have v2 := value_lt L2
  rw [l0] at v0
  rw [l1] at v1
  rw [l2] at v2
  have p2 : (2 ^ w) ^ (a.length - 2 * k) ≤ (2 ^ w) ^ k := Nat.pow_le_pow_right h0 (by omega)
  generalize a.take k = a0 at *
  generalize (a.drop k).take k = a1 at *
  generalize a.drop (2 * k) = a2 at *
  generalize hB : (2 ^ w) ^ k = B at *
  -- a0 + a2, and its carry as a limb
  obtain ⟨sv, sl, sL⟩ := sum_right h1 (by omega) L0 L2
  rw [l0, hB] at sv
  rw [l0] at sl
  have cL : (sum (2 ^ w) a0 a2).2.toNat < 2 ^ w := by have := (sum (2 ^ w) a0 a2).2.toNat_le; omega
  have one0L : Limbs (2 ^ w) ((sum (2 ^ w) a0 a2).1 ++ [(sum (2 ^ w) a0 a2).2.toNat]) := Limbs.append.2 ⟨sL, Limbs.cons.2 ⟨cL, .nil⟩⟩
  have one0l : ((sum (2 ^ w) a0 a2).1 ++ [(sum (2 ^ w) a0 a2).2.toNat]).length = k + 1 := by simp [sl]
  have one0v : value (2 ^ w) ((sum (2 ^ w) a0 a2).1 ++ [(sum (2 ^ w) a0 a2).2.toNat]) = value (2 ^ w) a0 + value (2 ^ w) a2 := by
    rw [value_append, sl, hB]; simp only [value, Nat.mul_zero, Nat.add_zero]; omega
  generalize (sum (2 ^ w) a0 a2).1 ++ [(sum (2 ^ w) a0 a2).2.toNat] = one0 at *
  -- the value at 1
  obtain ⟨ov, ol, oL⟩ := sum_right h1 (by omega) one0L L1
  rw [one0l] at ov ol
  have Bk : (2 ^ w) ^ (k + 1) = B * 2 ^ w := by rw [Nat.pow_succ, hB]
  rw [Bk] at ov
  have onev : value (2 ^ w) (sum (2 ^ w) one0 a1).1 = value (2 ^ w) a0 + value (2 ^ w) a1 + value (2 ^ w) a2 := by
    have : (sum (2 ^ w) one0 a1).2.toNat = 0 := by
      apply Decidable.byContradiction; intro c
      have : B * 2 ^ w * 1 ≤ B * 2 ^ w * (sum (2 ^ w) one0 a1).2.toNat := Nat.mul_le_mul_left _ (by omega)
      have : B * 4 ≤ B * 2 ^ w := Nat.mul_le_mul_left B (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega)
      omega
    rw [this] at ov; omega
  generalize (sum (2 ^ w) one0 a1).1 = one at *
  -- the value at 2
  obtain ⟨tv, tl, tL⟩ := sum_right h1 (by omega) oL L2
  rw [ol, Bk] at tv
  rw [ol] at tl
  have tv' : value (2 ^ w) (sum (2 ^ w) one a2).1 = value (2 ^ w) a0 + value (2 ^ w) a1 + 2 * value (2 ^ w) a2 := by
    have : (sum (2 ^ w) one a2).2.toNat = 0 := by
      apply Decidable.byContradiction; intro c
      have : B * 2 ^ w * 1 ≤ B * 2 ^ w * (sum (2 ^ w) one a2).2.toNat := Nat.mul_le_mul_left _ (by omega)
      have : B * 4 ≤ B * 2 ^ w := Nat.mul_le_mul_left B (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega)
      omega
    rw [this] at tv; omega
  obtain ⟨⟨kk, cv⟩, cl, cL'⟩ := combined_right .minus (w := w) (R := 1) (X := 0) (by omega) (by omega) tL L0 (by omega)
  rw [tl] at cv cl
  simp only [Op.apply] at cv
  -- the value at −1
  obtain ⟨dv, dl, dL⟩ := difference_right h1 (by omega) one0L L1
  rw [one0l] at dv dl
  have dne : (difference (2 ^ w) one0 a1).1 ≠ [] := by intro e; rw [e] at dl; simp at dl
  have eight : 8 * B ≤ B * 2 ^ w := by
    have := Nat.mul_le_mul_left B (show 8 ≤ 2 ^ w by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this)
    rw [Nat.mul_comm] at this; exact this
  rw [Bk] at dv
  generalize hP : B * 2 ^ w = P at dv eight Bk
  have dv' : ((value (2 ^ w) (difference (2 ^ w) one0 a1).1 + value (2 ^ w) a1 : Nat) : Int)
      = ((value (2 ^ w) one0 + (difference (2 ^ w) one0 a1).2.toNat * P : Nat) : Int) := by rw [dv, Nat.mul_comm P]
  have eight' : ((8 * B : Nat) : Int) ≤ (P : Int) := by exact_mod_cast eight
  rw [one0v] at dv'
  push_cast at dv' eight'
  obtain ⟨mv, ms, ml, mL⟩ := sign_right (by omega) dL dne (v := (value (2 ^ w) a0 : Int) - value (2 ^ w) a1 + value (2 ^ w) a2)
    ⟨(difference (2 ^ w) one0 a1).2.toNat, by rw [dl, Bk]; omega⟩
    (by
      rw [dl, Bk]
      have i0 : (value (2 ^ w) a0 : Int) < B := by exact_mod_cast v0
      have i1 : (value (2 ^ w) a1 : Int) < B := by exact_mod_cast v1
      have i2 : (value (2 ^ w) a2 : Int) < B := by have := Nat.lt_of_lt_of_le v2 p2; exact_mod_cast this
      omega)
  refine ⟨by rw [onev]; push_cast; omega, mv, ms, ?_, ol, by rw [ml, dl], cl, oL, mL, cL'⟩
  -- the value at 2 is below `β^(k+1)`, so modulo it, it's itself
  have tlt := value_lt cL'
  rw [cl, Bk] at tlt
  rw [tv', Bk] at cv
  have : kk = 0 := by
    have b1 : ((value (2 ^ w) (combined w 1 0 .minus (sum (2 ^ w) one a2).1 a0) : Nat) : Int) < (P : Int) := by exact_mod_cast tlt
    rcases Int.lt_or_le kk 0 with c1 | c1
    · have : kk * (P : Int) ≤ -(P : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (show kk ≤ -1 by omega) (show (0 : Int) ≤ P by omega); grind
      push_cast at cv; omega
    · rcases Int.lt_or_le 0 kk with c2 | c2
      · have : (P : Int) ≤ kk * P := by
          have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ kk by omega) (show (0 : Int) ≤ P by omega); grind
        push_cast at cv; omega
      · omega
  subst this
  push_cast at cv
  omega

/-- `add_at`, for any `x`: `r + x·β^j` modulo `β^n` for the `n` limbs of `r` (what of `x` would go past the end of `r` is left out). -/
theorem addAt_mod {β : Nat} (hβ : 1 < β) {r x : List Nat} {j : Nat} (hr : Limbs β r) (hx : Limbs β x) (ha : j ≤ r.length) :
    (∃ c : Int, (value β (addAt β r j x) : Int) = value β r + (β ^ j : Nat) * value β x + c * (β ^ r.length : Nat))
      ∧ (addAt β r j x).length = r.length ∧ Limbs β (addAt β r j x) := by
  obtain ⟨c, v, l, L⟩ := addAt_right hβ hr (hx.take (r.length - j)) ha (by simp; omega)
  have e : addAt β r j (x.take (r.length - j)) = addAt β r j x := by simp only [addAt, List.take_take, Nat.min_self]
  rw [e] at v l L
  refine ⟨⟨-(c : Int) - value β (x.drop (r.length - j)), ?_⟩, l, L⟩
  have cut : value β x = value β (x.take (r.length - j)) + β ^ (r.length - j) * value β (x.drop (r.length - j)) := by
    rcases Nat.le_total x.length (r.length - j) with h | h
    · rw [List.drop_of_length_le h, List.take_of_length_le h]; simp [value]
    · have := value_take_drop (β := β) x (r.length - j)
      rwa [List.length_take, Nat.min_eq_left h] at this
  have p : β ^ j * β ^ (r.length - j) = β ^ r.length := by rw [← Nat.pow_add]; congr 1; omega
  have v' : ((value β (addAt β r j x) + β ^ r.length * c : Nat) : Int) = ((value β r + β ^ j * value β (x.take (r.length - j)) : Nat) : Int) := by
    rw [v]
  have cut' : ((value β x : Nat) : Int) = ((value β (x.take (r.length - j)) + β ^ (r.length - j) * value β (x.drop (r.length - j)) : Nat) : Int) := by
    rw [← cut]
  have p' : ((β ^ j * β ^ (r.length - j) : Nat) : Int) = ((β ^ r.length : Nat) : Int) := by rw [p]
  push_cast at v' cut' p' ⊢
  rw [← p']
  rw [cut']
  grind

/-- A product's limbs, of its length, from what they are modulo the power of `β` of that length. -/
theorem exact_of_mod {β n : Nat} {xs : List Nat} {y : Nat} (hx : Limbs β xs) (hl : xs.length = n) (hy : y < β ^ n)
    (h : ∃ c : Int, (value β xs : Int) = y + c * (β ^ n : Nat)) : value β xs = y :=
  eq_of_same_mod (by have := value_lt hx; rwa [hl] at this) hy h

/-- `toom3`'s values of both numbers at 1, −1 and 2 and their products, and the products of the low and of the high thirds; and whether the value at −1 of
the product is below 0 (a square's isn't). -/
def toom3Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (same : Bool) (k : Nat) (a b : List Nat) : List (List Nat) × Bool :=
  let x := values3 w k a
  let y := if same then x else values3 w k b
  ([mul same x.1 y.1, mul same x.2.1 y.2.1, mul same x.2.2.1 y.2.2.1, mul same (a.take k) (b.take k), mul same (a.drop (2 * k)) (b.drop (2 * k))],
    !same && x.2.2.2 != y.2.2.2)

/-- `toom3`'s last lines: the products at 0 and ∞ where they go, the coefficient `c2` beside them, and `c1` and `c3` added. -/
def recompose3 (w k : Nat) (v : List (List Nat)) : List Nat :=
  let c2 := v.getD 1 []
  let r := v.getD 3 [] ++ c2.take (2 * k) ++ v.getD 4 []
  addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) r (4 * k) (c2.drop (2 * k))) k (v.getD 0 [])) (3 * k) (v.getD 2 [])

/-- `toom3`: the products, the steps that find the coefficients from them, and the coefficients where they go. (Where the code finds the two numbers of a
product to be one slice while they aren't one here, its square gives the same limbs.) -/
def toom3 (w : Nat) : Way := fun mul same a b =>
  let k := (a.length + 2) / 3
  let p := toom3Products w mul same k a b
  let v := exec w p.1 (toom3Steps p.2)
  recompose3 w k (v.take 3 ++ p.1.drop 3)

/-- The absolute values' product. -/
theorem abs_mul_abs (p q : Int) :
    (if p < 0 then -p else p) * (if q < 0 then -q else q) = if (decide (p < 0) != decide (q < 0)) = true then -(p * q) else p * q := by
  by_cases hp : p < 0 <;> by_cases hq : q < 0 <;> simp [hp, hq, Int.neg_mul, Int.mul_neg]

/-- What's said of five numbers, three working ones and two read, given what's said of each. -/
theorem holds_five {w L : Nat} {c : List Nat} {p0 p1 p2 p3 p4 : List Nat} {f0 f1 f2 f3 f4 : Form}
    (h0 : p0.length = L ∧ Limbs (2 ^ w) p0 ∧ f0.length = c.length ∧ (value (2 ^ w) p0 : Int) = f0.eval c)
    (h1 : p1.length = L ∧ Limbs (2 ^ w) p1 ∧ f1.length = c.length ∧ (value (2 ^ w) p1 : Int) = f1.eval c)
    (h2 : p2.length = L ∧ Limbs (2 ^ w) p2 ∧ f2.length = c.length ∧ (value (2 ^ w) p2 : Int) = f2.eval c)
    (h3 : p3.length ≤ L ∧ Limbs (2 ^ w) p3 ∧ f3.length = c.length ∧ (value (2 ^ w) p3 : Int) = f3.eval c)
    (h4 : p4.length ≤ L ∧ Limbs (2 ^ w) p4 ∧ f4.length = c.length ∧ (value (2 ^ w) p4 : Int) = f4.eval c) :
    Holds w 3 L c [p0, p1, p2, p3, p4] [f0, f1, f2, f3, f4] := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
    · exact h4.2.2.1
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨h0.1, 0, by show (value (2 ^ w) p0 : Int) = f0.eval c + 0 * _; rw [h0.2.2.2]; simp⟩
    · exact ⟨h1.1, 0, by show (value (2 ^ w) p1 : Int) = f1.eval c + 0 * _; rw [h1.2.2.2]; simp⟩
    · exact ⟨h2.1, 0, by show (value (2 ^ w) p2 : Int) = f2.eval c + 0 * _; rw [h2.2.2.2]; simp⟩
  · intro i hi hb
    simp only [List.length_cons, List.length_nil] at hb
    rcases (by omega : i = 3 ∨ i = 4) with rfl | rfl
    · exact ⟨h3.1, h3.2.2.2⟩
    · exact ⟨h4.1, h4.2.2.2⟩

/-- The coefficients of the product of two numbers' thirds. -/
def coeffs3 (β k : Nat) (a b : List Nat) : List Nat :=
  let a0 := value β (a.take k)
  let a1 := value β ((a.drop k).take k)
  let a2 := value β (a.drop (2 * k))
  let b0 := value β (b.take k)
  let b1 := value β ((b.drop k).take k)
  let b2 := value β (b.drop (2 * k))
  [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0, a1 * b2 + a2 * b1, a2 * b2]

/-- The coefficients of the product of two numbers' thirds, as numbers. -/
abbrev cs3 (A0 A1 A2 B0 B1 B2 : Nat) : List Nat := [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A1 * B2 + A2 * B1, A2 * B2]

theorem form3_one (A0 A1 A2 B0 B1 B2 : Nat) :
    ((A0 : Int) + A1 + A2) * ((B0 : Int) + B1 + B2) = Form.eval [1, 1, 1, 1, 1] (cs3 A0 A1 A2 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form3_two (A0 A1 A2 B0 B1 B2 : Nat) :
    ((A0 : Int) + 2 * A1 + 4 * A2) * ((B0 : Int) + 2 * B1 + 4 * B2) = Form.eval [1, 2, 4, 8, 16] (cs3 A0 A1 A2 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form3_minus (A0 A1 A2 B0 B1 B2 : Nat) :
    ((A0 : Int) - A1 + A2) * ((B0 : Int) - B1 + B2) = Form.eval [1, -1, 1, -1, 1] (cs3 A0 A1 A2 B0 B1 B2)
      ∧ -(((A0 : Int) - A1 + A2) * ((B0 : Int) - B1 + B2)) = Form.eval [-1, 1, -1, 1, -1] (cs3 A0 A1 A2 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form3_ends (A0 A1 A2 B0 B1 B2 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0] (cs3 A0 A1 A2 B0 B1 B2)
      ∧ ((A2 * B2 : Nat) : Int) = Form.eval [0, 0, 0, 0, 1] (cs3 A0 A1 A2 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- **`toom3`'s products are the values of the forms** that the steps start from, at the coefficients of the product. -/
theorem toom3Products_right {mul : Bool → List Nat → List Nat → List Nat} {same : Bool} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (hs : same = true → a = b) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (bl : b.length ≤ a.length) (k2 : 2 * k < b.length) (k3 : a.length ≤ 3 * k) :
    let P := toom3Products 64 mul same k a b
    Holds 64 3 (2 * k + 2) (coeffs3 (2 ^ 64) k a b) P.1 (toom3Forms P.2)
      ∧ (P.1.getD 3 []).length = 2 * k ∧ (P.1.getD 4 []).length = a.length + b.length - 4 * k := by
  have xa := values3_right (w := 64) (by omega) ha (by omega) k3
  have xb := values3_right (w := 64) (by omega) hb k2 (by omega)
  have exy : same = true → values3 64 k a = values3 64 k b := fun h => by rw [hs h]
  have eab : same = true → value (2 ^ 64) (a.take k) = value (2 ^ 64) (b.take k) ∧ value (2 ^ 64) ((a.drop k).take k) = value (2 ^ 64) ((b.drop k).take k)
      ∧ value (2 ^ 64) (a.drop (2 * k)) = value (2 ^ 64) (b.drop (2 * k)) := fun h => by rw [hs h]; exact ⟨rfl, rfl, rfl⟩
  have ey : (if same = true then values3 64 k a else values3 64 k b) = values3 64 k b := by
    split
    · rename_i h; rw [hs h]
    · rfl
  have pa0 : (a.take k).length = k := by simp; omega
  have pb0 : (b.take k).length = k := by simp; omega
  have pa2 : (a.drop (2 * k)).length = a.length - 2 * k := by simp
  have pb2 : (b.drop (2 * k)).length = b.length - 2 * k := by simp
  obtain ⟨v3, l3, L3⟩ := hm same (a.take k) (b.take k) (fun h => by rw [hs h]) (ha.take k) (hb.take k) (by omega) (by omega)
  obtain ⟨v4, l4, L4⟩ := hm same (a.drop (2 * k)) (b.drop (2 * k)) (fun h => by rw [hs h]) (ha.drop _) (hb.drop _) (by omega) (by omega)
  have l3' : (mul same (a.take k) (b.take k)).length = 2 * k := by rw [l3, pa0, pb0]; omega
  have l4' : (mul same (a.drop (2 * k)) (b.drop (2 * k))).length ≤ 2 * k + 2 := by rw [l4, pa2, pb2]; omega
  have l4'' : (mul same (a.drop (2 * k)) (b.drop (2 * k))).length = a.length + b.length - 4 * k := by rw [l4, pa2, pb2]; omega
  clear l3 l4
  simp only [toom3Products, ey, coeffs3]
  generalize values3 64 k a = x at *
  generalize values3 64 k b = y at *
  obtain ⟨x1, xm, xs, x2, x1l, xml, x2l, x1L, xmL, x2L⟩ := xa
  obtain ⟨y1, ym, ys, y2, y1l, yml, y2l, y1L, ymL, y2L⟩ := xb
  obtain ⟨v0, l0, L0⟩ := hm same x.1 y.1 (fun h => by rw [exy h]) x1L y1L (by omega) (by omega)
  obtain ⟨vm, lm, Lm⟩ := hm same x.2.1 y.2.1 (fun h => by rw [exy h]) xmL ymL (by omega) (by omega)
  obtain ⟨v2, l2, L2⟩ := hm same x.2.2.1 y.2.2.1 (fun h => by rw [exy h]) x2L y2L (by omega) (by omega)
  have l0' : (mul same x.1 y.1).length = 2 * k + 2 := by rw [l0, x1l, y1l]; omega
  have lm' : (mul same x.2.1 y.2.1).length = 2 * k + 2 := by rw [lm, xml, yml]; omega
  have l2' : (mul same x.2.2.1 y.2.2.1).length = 2 * k + 2 := by rw [l2, x2l, y2l]; omega
  clear l0 lm l2
  generalize mul same x.1 y.1 = q0 at *
  generalize mul same x.2.1 y.2.1 = qm at *
  generalize mul same x.2.2.1 y.2.2.1 = q2 at *
  generalize mul same (a.take k) (b.take k) = q3 at *
  generalize mul same (a.drop (2 * k)) (b.drop (2 * k)) = q4 at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) (a.drop (2 * k)) = A2 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  refine ⟨?_, l3', l4''⟩
  apply holds_five
  · refine ⟨l0', L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [x1, y1]; exact form3_one A0 A1 A2 B0 B1 B2
  · refine ⟨lm', Lm, by split <;> rfl, ?_⟩
    rw [vm]; push_cast; rw [xm, ym, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xs, ys]
      by_cases hc : (decide ((A0 : Int) - A1 + A2 < 0) != decide ((B0 : Int) - B1 + B2 < 0)) = true
      · simp only [hc, ite_true]; exact (form3_minus A0 A1 A2 B0 B1 B2).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form3_minus A0 A1 A2 B0 B1 B2).1
    · obtain ⟨e0, e1, e2⟩ := eab rfl
      subst e0 e1 e2
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form3_minus A0 A1 A2 A0 A1 A2).1
  · refine ⟨l2', L2, rfl, ?_⟩
    rw [v2]; push_cast; rw [x2, y2]; exact form3_two A0 A1 A2 B0 B1 B2
  · refine ⟨by rw [l3']; omega, L3, rfl, ?_⟩
    rw [v3]; exact (form3_ends A0 A1 A2 B0 B1 B2).1
  · refine ⟨l4', L4, rfl, ?_⟩
    rw [v4]; exact (form3_ends A0 A1 A2 B0 B1 B2).2

/-- The sum that `toom3`'s last lines make. -/
theorem recompose3_sum {F R2 R1 R U0 U1 U2 U3 U4 T D K P c1 c2 c3 : Int}
    (a1 : R1 = R + K ^ 4 * D + c1 * P) (a2 : R2 = R1 + K * U0 + c2 * P) (a3 : F = R2 + K ^ 3 * U2 + c3 * P)
    (cut : U1 = T + K ^ 2 * D) (rv : R = U3 + K ^ 2 * T + K ^ 4 * U4) :
    F = U3 + K * U0 + K ^ 2 * U1 + K ^ 3 * U2 + K ^ 4 * U4 + (c1 + c2 + c3) * P := by
  subst a1 a2 a3 cut rv; grind

/-- **`toom3`'s last lines put the coefficients where they go,** modulo `β^N` for the product's `N` limbs. -/
theorem recompose3_right {w k N : Nat} (hw : 0 < w) {v : List (List Nat)} {C0 C1 C2 C3 C4 : Nat} (hN : 4 * k ≤ N)
    (e0 : (v.getD 0 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 0 []) ∧ value (2 ^ w) (v.getD 0 []) = C1)
    (e1 : (v.getD 1 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 1 []) ∧ value (2 ^ w) (v.getD 1 []) = C2)
    (e2 : (v.getD 2 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 2 []) ∧ value (2 ^ w) (v.getD 2 []) = C3)
    (e3 : (v.getD 3 []).length = 2 * k ∧ Limbs (2 ^ w) (v.getD 3 []) ∧ value (2 ^ w) (v.getD 3 []) = C0)
    (e4 : (v.getD 4 []).length = N - 4 * k ∧ Limbs (2 ^ w) (v.getD 4 []) ∧ value (2 ^ w) (v.getD 4 []) = C4) :
    (∃ c : Int, (value (2 ^ w) (recompose3 w k v) : Int)
        = C0 + ((2 ^ w) ^ k : Nat) * C1 + ((2 ^ w) ^ k : Nat) ^ 2 * C2 + ((2 ^ w) ^ k : Nat) ^ 3 * C3 + ((2 ^ w) ^ k : Nat) ^ 4 * C4
          + c * ((2 ^ w) ^ N : Nat))
      ∧ (recompose3 w k v).length = N ∧ Limbs (2 ^ w) (recompose3 w k v) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [recompose3]
  generalize v.getD 0 [] = u0 at *
  generalize v.getD 1 [] = u1 at *
  generalize v.getD 2 [] = u2 at *
  generalize v.getD 3 [] = u3 at *
  generalize v.getD 4 [] = u4 at *
  obtain ⟨l0, L0, v0⟩ := e0
  obtain ⟨l1, L1, v1⟩ := e1
  obtain ⟨l2, L2, v2⟩ := e2
  obtain ⟨l3, L3, v3⟩ := e3
  obtain ⟨l4, L4, v4⟩ := e4
  have tl : (u1.take (2 * k)).length = 2 * k := by simp; omega
  have cut := value_take_drop (β := 2 ^ w) u1 (2 * k)
  rw [tl] at cut
  have rl : (u3 ++ u1.take (2 * k) ++ u4).length = N := by simp only [List.length_append, l3, tl, l4]; omega
  have rL : Limbs (2 ^ w) (u3 ++ u1.take (2 * k) ++ u4) := Limbs.append.2 ⟨Limbs.append.2 ⟨L3, L1.take _⟩, L4⟩
  have rv : value (2 ^ w) (u3 ++ u1.take (2 * k) ++ u4)
      = value (2 ^ w) u3 + (2 ^ w) ^ (2 * k) * value (2 ^ w) (u1.take (2 * k)) + (2 ^ w) ^ (4 * k) * value (2 ^ w) u4 := by
    rw [value_append, value_append, List.length_append, l3, tl, show 2 * k + 2 * k = 4 * k by omega]
  generalize u3 ++ u1.take (2 * k) ++ u4 = r at *
  obtain ⟨⟨c1, a1⟩, al1, aL1⟩ := addAt_mod h1 rL (L1.drop (2 * k)) (by omega : 4 * k ≤ r.length)
  generalize addAt (2 ^ w) r (4 * k) (u1.drop (2 * k)) = r1 at *
  obtain ⟨⟨c2, a2⟩, al2, aL2⟩ := addAt_mod h1 aL1 L0 (by omega : k ≤ r1.length)
  generalize addAt (2 ^ w) r1 k u0 = r2 at *
  obtain ⟨⟨c3, a3⟩, al3, aL3⟩ := addAt_mod h1 aL2 L2 (by omega : 3 * k ≤ r2.length)
  refine ⟨⟨c1 + c2 + c3, ?_⟩, by omega, aL3⟩
  rw [al2, al1, rl] at a3
  rw [al1, rl] at a2
  rw [rl] at a1
  have p2 : (2 ^ w) ^ (2 * k) = ((2 ^ w) ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have p3 : (2 ^ w) ^ (3 * k) = ((2 ^ w) ^ k) ^ 3 := by rw [show 3 * k = k * 3 by omega, Nat.pow_mul]
  have p4 : (2 ^ w) ^ (4 * k) = ((2 ^ w) ^ k) ^ 4 := by rw [show 4 * k = k * 4 by omega, Nat.pow_mul]
  rw [p2] at cut rv
  rw [p4] at rv a1
  rw [p3] at a3
  generalize (2 ^ w) ^ k = K at *
  generalize (2 ^ w) ^ N = P at *
  have cut' : (value (2 ^ w) u1 : Int) = value (2 ^ w) (u1.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u1.drop (2 * k)) := by exact_mod_cast cut
  have rv' : (value (2 ^ w) r : Int) = value (2 ^ w) u3 + (K : Int) ^ 2 * value (2 ^ w) (u1.take (2 * k)) + (K : Int) ^ 4 * value (2 ^ w) u4 := by
    exact_mod_cast rv
  push_cast at a1 a2 a3 ⊢
  rw [← v0, ← v1, ← v2, ← v3, ← v4]
  exact recompose3_sum a1 a2 a3 cut' rv'

/-- Five numbers as a list of them. -/
theorem five {α : Type} {l : List α} (h : l.length = 5) : ∃ x0 x1 x2 x3 x4, l = [x0, x1, x2, x3, x4] := by
  match l, h with
  | [x0, x1, x2, x3, x4], _ => exact ⟨x0, x1, x2, x3, x4, rfl⟩

/-- What the steps leave in a working number, where its form is that of a coefficient that's below `β^L`. -/
theorem Holds.out {w n L : Nat} {c : List Nat} {b : List (List Nat)} {F : List Form} (h : Holds w n L c b F) {i : Nat} (hi : i < n)
    {y : Nat} (hy : y < (2 ^ w) ^ L) (e : (F.getD i []).eval c = y) :
    value (2 ^ w) (b.getD i []) = y ∧ (b.getD i []).length = L ∧ Limbs (2 ^ w) (b.getD i []) := by
  obtain ⟨l, k, v⟩ := h.working i hi
  have L' := h.limbs i (by have := h.enough; omega)
  exact ⟨exact_of_mod L' l hy ⟨k, by rw [v, e]⟩, l, L'⟩

/-- The coefficients of the product of two numbers' thirds are below three times the square of a third's `β^k`. -/
theorem coeffs3_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 3 * k) (kb : b.length ≤ 3 * k) :
    ∀ x ∈ coeffs3 (2 ^ 64) k a b, x < 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have part {xs : List Nat} (hx : Limbs (2 ^ 64) xs) (l : xs.length ≤ k) : value (2 ^ 64) xs < (2 ^ 64) ^ k :=
    Nat.lt_of_lt_of_le (value_lt hx) (Nat.pow_le_pow_right (by decide) l)
  have a0 := part (ha.take k) (by simp only [List.length_take]; omega)
  have a1 := part ((ha.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a2 := part (ha.drop (2 * k)) (by simp only [List.length_drop]; omega)
  have b0 := part (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part ((hb.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b2 := part (hb.drop (2 * k)) (by simp only [List.length_drop]; omega)
  simp only [coeffs3]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) (a.drop (2 * k)) = A2 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0
  have := m a1 b2; have := m a2 b1; have := m a2 b2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Room for the steps' exact divisions: three squares of `β^k` times the bound on a sum of a form's integers are below `β^(2k + 2)`. -/
theorem room3 (k : Nat) : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) * (2 ^ 128 / 4) ≤ (2 ^ 64) ^ (2 * k + 2) := by
  rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide,
    show (2 : Nat) ^ 128 / 4 = 2 ^ 126 by decide]
  generalize (2 ^ 64) ^ k = K
  have h : 3 * 2 ^ 126 ≤ (2 : Nat) ^ 128 := by decide
  have := Nat.mul_le_mul_left (K * K) h
  rw [Nat.mul_comm 3 (K * K), Nat.mul_assoc]
  exact this

/-- The product of two numbers by their thirds. -/
theorem thirds_product {β k : Nat} {a b : List Nat} (ka : 2 * k ≤ a.length) (kb : 2 * k ≤ b.length) :
    value β (a.take k) * value β (b.take k)
      + β ^ k * (value β (a.take k) * value β ((b.drop k).take k) + value β ((a.drop k).take k) * value β (b.take k))
      + (β ^ k) ^ 2 * (value β (a.take k) * value β (b.drop (2 * k)) + value β ((a.drop k).take k) * value β ((b.drop k).take k)
          + value β (a.drop (2 * k)) * value β (b.take k))
      + (β ^ k) ^ 3 * (value β ((a.drop k).take k) * value β (b.drop (2 * k)) + value β (a.drop (2 * k)) * value β ((b.drop k).take k))
      + (β ^ k) ^ 4 * (value β (a.drop (2 * k)) * value β (b.drop (2 * k)))
    = value β a * value β b := by
  have p2 : β ^ (2 * k) = (β ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  rw [thirds ka, thirds kb, p2]
  generalize β ^ k = K
  generalize value β (a.take k) = A0
  generalize value β ((a.drop k).take k) = A1
  generalize value β (a.drop (2 * k)) = A2
  generalize value β (b.take k) = B0
  generalize value β ((b.drop k).take k) = B1
  generalize value β (b.drop (2 * k)) = B2
  grind

/-- The product of two numbers by the coefficients of their thirds' product. -/
theorem coeffs3_sum {β k : Nat} {a b : List Nat} (ka : 2 * k ≤ a.length) (kb : 2 * k ≤ b.length) :
    (coeffs3 β k a b).getD 0 0 + β ^ k * (coeffs3 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs3 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs3 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs3 β k a b).getD 4 0 = value β a * value β b := by
  rw [← thirds_product ka kb]; rfl

/-- **`toom3` is the product,** for numbers of which the shorter one has a top third. -/
theorem toom3_right : Gives (2 ^ 64) 3 (toom3 64) := by
  intro mul same a b hm hs ha hb bl big
  have e1 : a.length + 3 - 1 = a.length + 2 := by omega
  rw [e1] at hm big
  simp only [show (3 : Nat) - 1 = 2 from rfl] at big
  simp only [toom3]
  generalize hk : (a.length + 2) / 3 = k at hm big ⊢
  have k3 : a.length ≤ 3 * k := by omega
  have bnd := coeffs3_lt (k := k) ha hb k3 (by omega)
  obtain ⟨H, l3, l4⟩ := toom3Products_right hm hs ha hb bl big k3
  have F := exec_right (by decide) (by decide) bnd (room3 k) (toom3Steps (toom3Products 64 mul same k a b).2) H (toom3Steps_right _)
  generalize toom3Products 64 mul same k a b = P at H F l3 l4 ⊢
  generalize exec 64 P.1 (toom3Steps P.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, hP⟩ := five (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, hV⟩ := five (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l3 l4 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4].take 3 ++ [p0, p1, p2, p3, p4].drop 3 = [v0, v1, v2, p3, p4] := rfl
  rw [ev]
  have cap : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room3 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 5) : (coeffs3 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs3 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs3]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 1) (by decide)) (by simp [coeffs3, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 2) (by decide)) (by simp [coeffs3, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 3) (by decide)) (by simp [coeffs3, Form.eval])
  obtain ⟨_, r3⟩ := H.read 3 (by decide) (by simp)
  obtain ⟨_, r4⟩ := H.read 4 (by decide) (by simp)
  have L3 := H.limbs 3 (by simp)
  have L4 := H.limbs 4 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 r3 r4 L3 L4 l3 l4
  have v3 : value (2 ^ 64) p3 = (coeffs3 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom3Forms P.2).getD 3 []).eval (coeffs3 (2 ^ 64) k a b) = (((coeffs3 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom3Forms, coeffs3, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r3; exact_mod_cast r3
  have v4 : value (2 ^ 64) p4 = (coeffs3 (2 ^ 64) k a b).getD 4 0 := by
    have e : ((toom3Forms P.2).getD 4 []).eval (coeffs3 (2 ^ 64) k a b) = (((coeffs3 (2 ^ 64) k a b).getD 4 0 : Nat) : Int) := by
      simp only [toom3Forms, coeffs3, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r4; exact_mod_cast r4
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose3_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, p3, p4]) (by decide) (by omega)
    ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨l3, L3, v3⟩ ⟨l4, L4, v4⟩
  have t := coeffs3_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs3 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs3 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs3 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs3 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs3 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose3 64 k [v0, v1, v2, p3, p4]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 : Nat) : Int) = ((VA * VB : Nat) : Int) := by rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-4 -/

/-- Toom-4's steps (`interpolate`) on the products at 2, 1, −1, 1/2 and −1/2 (numbers 0 to 4; the last two times 64) and those at 0 and ∞ (5 and 6),
for the signs of the values at −1 and −1/2: the coefficients `c5`, `c4`, `c3`, `c2`, `c1` come out in 0 to 4. -/
def toom4Steps (below below' : Bool) : List Step :=
  [if below then .add 2 1 else .comb 2 1 0 0 .less, .exact 2 1 1, if below' then .add 4 3 else .comb 4 3 0 0 .less, .add 0 3, .sub 1 2, .sub 3 6,
    .comb 3 5 0 6 .minus, .comb 3 4 1 0 .minus, .sub 0 1, .comb 0 1 0 6 .minus, .sub 1 5, .sub 1 6, .addMul 0 1 45, .comb 3 1 0 3 .minus,
    .exact 3 3 3, .sub 4 0, .comb 0 2 0 4 .minus, .exact 0 1 3, .exact 0 0 3, .sub 1 3, .sub 2 0, .addMul 4 0 30, .exact 4 2 15, .sub 0 4]

/-- The values of the product at 2, 1, −1 (or its negation), 1/2 and −1/2 (or its negation; both times 64), and at 0 and ∞, as forms in its
coefficients `c0, …, c6`. -/
def toom4Forms (below below' : Bool) : List Form :=
  [[1, 2, 4, 8, 16, 32, 64], [1, 1, 1, 1, 1, 1, 1],
    if below then [-1, 1, -1, 1, -1, 1, -1] else [1, -1, 1, -1, 1, -1, 1], [64, 32, 16, 8, 4, 2, 1],
    if below' then [-64, 32, -16, 8, -4, 2, -1] else [64, -32, 16, -8, 4, -2, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1]]

/-- Toom-4's steps give the coefficients, whatever the signs of the values at −1 and −1/2. -/
theorem toom4Steps_right (below below' : Bool) :
    run 64 5 (2 ^ 128 / 4) (toom4Forms below below') (toom4Steps below below')
      = some [[0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
          [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1]] := by
  cases below <;> cases below' <;> decide

/-- A number below `N` that is `y` modulo `N`, for a `y` between 0 and `N`, is `y`. -/
theorem exact_int {N x : Nat} {y : Int} (hx : x < N) (lo : 0 ≤ y) (hi : y < N) (h : ∃ c : Int, (x : Int) = y + c * N) : (x : Int) = y := by
  obtain ⟨c, h⟩ := h
  rcases Int.lt_or_le c 0 with c1 | c1
  · have : c * (N : Int) ≤ -(N : Int) := by have := Int.mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) (show (0 : Int) ≤ N by omega); grind
    omega
  · rcases Int.lt_or_le 0 c with c2 | c2
    · have : (N : Int) ≤ c * N := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) (show (0 : Int) ≤ N by omega); grind
      omega
    · have : c = 0 := by omega
      subst this; omega

/-- A part of a number, of at most `k` limbs, is below `β^k`. -/
theorem part_lt {w k : Nat} {xs : List Nat} (hx : Limbs (2 ^ w) xs) (l : xs.length ≤ k) : value (2 ^ w) xs < (2 ^ w) ^ k :=
  Nat.lt_of_lt_of_le (value_lt hx) (Nat.pow_le_pow_right (Nat.two_pow_pos w) l)

/-- A sum of two numbers of `k` limbs and fewer, with its carry as a limb above them: `k + 1` limbs. -/
theorem sum_up {w k : Nat} (hw : 0 < w) {x y : List Nat} (hx : Limbs (2 ^ w) x) (hy : Limbs (2 ^ w) y) (lx : x.length = k) (ly : y.length ≤ k) :
    value (2 ^ w) ((sum (2 ^ w) x y).1 ++ [(sum (2 ^ w) x y).2.toNat]) = value (2 ^ w) x + value (2 ^ w) y
      ∧ ((sum (2 ^ w) x y).1 ++ [(sum (2 ^ w) x y).2.toNat]).length = k + 1 ∧ Limbs (2 ^ w) ((sum (2 ^ w) x y).1 ++ [(sum (2 ^ w) x y).2.toNat]) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨sv, sl, sL⟩ := sum_right h1 (by omega) hx hy
  rw [lx] at sv sl
  have cL : (sum (2 ^ w) x y).2.toNat < 2 ^ w := by have := (sum (2 ^ w) x y).2.toNat_le; omega
  refine ⟨?_, by simp [sl], Limbs.append.2 ⟨sL, Limbs.cons.2 ⟨cL, .nil⟩⟩⟩
  rw [value_append, sl]; simp only [value, Nat.mul_zero, Nat.add_zero]; omega

/-- `at_one`: the values at 1 and −1 of the polynomial with the coefficients `a0, …, a3`, in `k + 1` limbs each, the second one as its absolute value, and
whether it's below 0: `a0 + a2` and `a1 + a3`, their difference and then their sum. -/
def atOne (w : Nat) (a0 a1 a2 a3 : List Nat) : List Nat × List Nat × Bool :=
  let s := sum (2 ^ w) a0 a2
  let one := s.1 ++ [s.2.toNat]
  let t := sum (2 ^ w) a1 a3
  let m := combined w 0 0 .less (t.1 ++ [t.2.toNat]) one
  let sg := sign w m
  (combined w 1 0 .minus one m, sg.1, sg.2)

/-- `at_half`: the values at 1/2 and −1/2 times 8, in `k + 1` limbs each, the second one as its absolute value, and whether it's below 0:
`e = 4·a0 + a2` and `o = 4·a1 + a3`, then `2·e − o` and `4·e − (2·e − o)`. -/
def atHalf (w k : Nat) (a0 a1 a2 a3 : List Nat) : List Nat × List Nat × Bool :=
  let e := combined w 0 2 .plus (a2 ++ [0]) a0
  let o := combined w 0 2 .plus (a3 ++ List.replicate (k + 1 - a3.length) 0) a1
  let m := combined w 0 1 .less o e
  let sg := sign w m
  (combined w 2 0 .minus e m, sg.1, sg.2)

/-- `at_two`: the value at 2, in `k + 1` limbs: `((2·a3 + a2)·2 + a1)·2 + a0`. -/
def atTwo (w k : Nat) (a0 a1 a2 a3 : List Nat) : List Nat :=
  combined w 1 0 .plus (combined w 1 0 .plus (combined w 1 0 .plus (a3 ++ List.replicate (k + 1 - a3.length) 0) a2) a1) a0

/-- What a row of `combined` that may wrap gives, in numbers: its value modulo `β^n` from those of its numbers modulo `β^n`. -/
theorem combined_mod {w R X : Nat} (op : Op) (hR : R < w) (hX : X < w) {r x : List Nat} (hr : Limbs (2 ^ w) r) (hx : Limbs (2 ^ w) x)
    (hl : x.length ≤ r.length) {u v : Int} (hu : ∃ c : Int, (value (2 ^ w) r : Int) = u + c * ((2 ^ w) ^ r.length : Nat))
    (hv : ∃ c : Int, (value (2 ^ w) x : Int) = v + c * ((2 ^ w) ^ r.length : Nat)) :
    (∃ c : Int, (value (2 ^ w) (combined w R X op r x) : Int) = op.apply (2 ^ R * u) (2 ^ X * v) + c * ((2 ^ w) ^ r.length : Nat))
      ∧ (combined w R X op r x).length = r.length ∧ Limbs (2 ^ w) (combined w R X op r x) := by
  obtain ⟨⟨k, cv⟩, cl, cL⟩ := combined_right op hR hX hr hx hl
  obtain ⟨cu, hu⟩ := hu
  obtain ⟨cv', hv⟩ := hv
  refine ⟨?_, cl, cL⟩
  generalize ((2 ^ w) ^ r.length : Nat) = N at *
  cases op
  · exact ⟨k + 2 ^ R * cu + 2 ^ X * cv', by simp only [Op.apply] at cv ⊢; rw [cv, hu, hv]; grind⟩
  · exact ⟨k + 2 ^ R * cu - 2 ^ X * cv', by simp only [Op.apply] at cv ⊢; rw [cv, hu, hv]; grind⟩
  · exact ⟨k - 2 ^ R * cu + 2 ^ X * cv', by simp only [Op.apply] at cv ⊢; rw [cv, hu, hv]; grind⟩

/-- `β^(k+1)` is at least 32 times `β^k`. -/
theorem room_up {w : Nat} (hw : 5 ≤ w) (k : Nat) : 32 * (2 ^ w) ^ k ≤ (2 ^ w) ^ (k + 1) := by
  have : 32 ≤ 2 ^ w := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this
  rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ this

/-- A part of `k` limbs and fewer with zeros above it to `k + 1` limbs. -/
theorem paddedPart {w k : Nat} {x : List Nat} (hx : Limbs (2 ^ w) x) (l : x.length ≤ k) :
    value (2 ^ w) (x ++ List.replicate (k + 1 - x.length) 0) = value (2 ^ w) x ∧ (x ++ List.replicate (k + 1 - x.length) 0).length = k + 1
      ∧ Limbs (2 ^ w) (x ++ List.replicate (k + 1 - x.length) 0) :=
  ⟨by rw [value_append, value_zeros]; simp, by simp; omega, Limbs.append.2 ⟨hx, Limbs.zeros (Nat.two_pow_pos w) _⟩⟩

/-- **`at_one` gives the values at 1 and −1,** the second one with its sign. -/
theorem atOne_right {w k : Nat} (hw : 5 ≤ w) {a0 a1 a2 a3 : List Nat} (L0 : Limbs (2 ^ w) a0) (L1 : Limbs (2 ^ w) a1) (L2 : Limbs (2 ^ w) a2)
    (L3 : Limbs (2 ^ w) a3) (l0 : a0.length = k) (l1 : a1.length = k) (l2 : a2.length ≤ k) (l3 : a3.length ≤ k) :
    let v := atOne w a0 a1 a2 a3
    let e := (value (2 ^ w) a0 : Int) - value (2 ^ w) a1 + value (2 ^ w) a2 - value (2 ^ w) a3
    (value (2 ^ w) v.1 : Int) = value (2 ^ w) a0 + value (2 ^ w) a1 + value (2 ^ w) a2 + value (2 ^ w) a3
      ∧ (value (2 ^ w) v.2.1 : Int) = (if e < 0 then -e else e) ∧ v.2.2 = decide (e < 0)
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ Limbs (2 ^ w) v.1 ∧ Limbs (2 ^ w) v.2.1 := by
  have b0 := part_lt L0 (by omega : a0.length ≤ k)
  have b1 := part_lt L1 (by omega : a1.length ≤ k)
  have b2 := part_lt L2 (by omega : a2.length ≤ k)
  have b3 := part_lt L3 l3
  have big := room_up hw k
  obtain ⟨ov, ol, oL⟩ := sum_up (by omega) L0 L2 l0 (by omega)
  obtain ⟨tv, tl, tL⟩ := sum_up (by omega) L1 L3 l1 l3
  simp only [atOne]
  generalize (sum (2 ^ w) a0 a2).1 ++ [(sum (2 ^ w) a0 a2).2.toNat] = one at *
  generalize (sum (2 ^ w) a1 a3).1 ++ [(sum (2 ^ w) a1 a3).2.toNat] = t at *
  obtain ⟨⟨c1, mv⟩, ml, mL⟩ := combined_mod .less (R := 0) (X := 0) (by omega) (by omega) tL oL (by omega)
    (u := (value (2 ^ w) a1 : Int) + value (2 ^ w) a3) (v := (value (2 ^ w) a0 : Int) + value (2 ^ w) a2)
    ⟨0, by rw [tv]; simp⟩ ⟨0, by rw [ov]; simp⟩
  rw [tl] at mv ml
  generalize combined w 0 0 .less t one = m at *
  obtain ⟨⟨c2, rv⟩, rl, rL⟩ := combined_mod .minus (R := 1) (X := 0) (by omega) (by omega) oL mL (by omega)
    (u := (value (2 ^ w) a0 : Int) + value (2 ^ w) a2) (v := (value (2 ^ w) a0 : Int) + value (2 ^ w) a2 - (value (2 ^ w) a1 + value (2 ^ w) a3))
    ⟨0, by rw [ov]; simp⟩ ⟨c1, by rw [ol, mv]; simp [Op.apply]⟩
  rw [ol] at rv rl
  have mne : m ≠ [] := by intro e; rw [e] at ml; simp at ml
  generalize hK : (2 ^ w) ^ k = K at *
  generalize hN : (2 ^ w) ^ (k + 1) = N at *
  obtain ⟨sv, ss, sl, sL⟩ := sign_right (by omega) mL mne (v := (value (2 ^ w) a0 : Int) - value (2 ^ w) a1 + value (2 ^ w) a2 - value (2 ^ w) a3)
    ⟨c1, by rw [ml, hN, mv]; simp only [Op.apply]; omega⟩ (by rw [ml, hN]; omega)
  refine ⟨?_, sv, ss, rl, by rw [sl, ml], rL, sL⟩
  have rlt := value_lt rL
  rw [rl, hN] at rlt
  exact exact_int (N := N) rlt (by omega) (by omega) ⟨c2, by rw [rv]; simp only [Op.apply]; omega⟩

/-- **`at_half` gives the values at 1/2 and −1/2, times 8,** the second one with its sign. -/
theorem atHalf_right {w k : Nat} (hw : 5 ≤ w) {a0 a1 a2 a3 : List Nat} (L0 : Limbs (2 ^ w) a0) (L1 : Limbs (2 ^ w) a1) (L2 : Limbs (2 ^ w) a2)
    (L3 : Limbs (2 ^ w) a3) (l0 : a0.length = k) (l1 : a1.length = k) (l2 : a2.length = k) (l3 : a3.length ≤ k) :
    let v := atHalf w k a0 a1 a2 a3
    let e := 8 * (value (2 ^ w) a0 : Int) - 4 * value (2 ^ w) a1 + 2 * value (2 ^ w) a2 - value (2 ^ w) a3
    (value (2 ^ w) v.1 : Int) = 8 * value (2 ^ w) a0 + 4 * value (2 ^ w) a1 + 2 * value (2 ^ w) a2 + value (2 ^ w) a3
      ∧ (value (2 ^ w) v.2.1 : Int) = (if e < 0 then -e else e) ∧ v.2.2 = decide (e < 0)
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ Limbs (2 ^ w) v.1 ∧ Limbs (2 ^ w) v.2.1 := by
  have b0 := part_lt L0 (by omega : a0.length ≤ k)
  have b1 := part_lt L1 (by omega : a1.length ≤ k)
  have b2 := part_lt L2 (by omega : a2.length ≤ k)
  have b3 := part_lt L3 l3
  have big := room_up hw k
  obtain ⟨zv, zl, zL⟩ := paddedPart (k := k) L2 (by omega)
  have z2 : a2 ++ [0] = a2 ++ List.replicate (k + 1 - a2.length) 0 := by rw [l2, show k + 1 - k = 1 by omega]; rfl
  obtain ⟨pv, pl, pL⟩ := paddedPart (k := k) L3 l3
  simp only [atHalf, z2]
  generalize a2 ++ List.replicate (k + 1 - a2.length) 0 = z at *
  generalize a3 ++ List.replicate (k + 1 - a3.length) 0 = p at *
  obtain ⟨⟨c1, ev⟩, el, eL⟩ := combined_mod .plus (R := 0) (X := 2) (by omega) (by omega) zL L0 (by omega)
    (u := (value (2 ^ w) a2 : Int)) (v := (value (2 ^ w) a0 : Int)) ⟨0, by rw [zv]; simp⟩ ⟨0, by simp⟩
  rw [zl] at ev el
  generalize combined w 0 2 .plus z a0 = e at *
  obtain ⟨⟨c2, ov⟩, ol, oL⟩ := combined_mod .plus (R := 0) (X := 2) (by omega) (by omega) pL L1 (by omega)
    (u := (value (2 ^ w) a3 : Int)) (v := (value (2 ^ w) a1 : Int)) ⟨0, by rw [pv]; simp⟩ ⟨0, by simp⟩
  rw [pl] at ov ol
  generalize combined w 0 2 .plus p a1 = o at *
  obtain ⟨⟨c3, mv⟩, ml, mL⟩ := combined_mod .less (R := 0) (X := 1) (by omega) (by omega) oL eL (by omega)
    (u := 4 * (value (2 ^ w) a1 : Int) + value (2 ^ w) a3) (v := 4 * (value (2 ^ w) a0 : Int) + value (2 ^ w) a2)
    ⟨c2, by rw [ol, ov]; simp only [Op.apply]; omega⟩ ⟨c1, by rw [ol, ev]; simp only [Op.apply]; omega⟩
  rw [ol] at mv ml
  generalize combined w 0 1 .less o e = m at *
  obtain ⟨⟨c4, rv⟩, rl, rL⟩ := combined_mod .minus (R := 2) (X := 0) (by omega) (by omega) eL mL (by omega)
    (u := 4 * (value (2 ^ w) a0 : Int) + value (2 ^ w) a2)
    (v := 8 * (value (2 ^ w) a0 : Int) - 4 * value (2 ^ w) a1 + 2 * value (2 ^ w) a2 - value (2 ^ w) a3)
    ⟨c1, by rw [el, ev]; simp only [Op.apply]; omega⟩ ⟨c3, by rw [el, mv]; simp only [Op.apply]; omega⟩
  rw [el] at rv rl
  have mne : m ≠ [] := by intro e; rw [e] at ml; simp at ml
  generalize hK : (2 ^ w) ^ k = K at *
  generalize hN : (2 ^ w) ^ (k + 1) = N at *
  obtain ⟨sv, ss, sl, sL⟩ := sign_right (by omega) mL mne
    (v := 8 * (value (2 ^ w) a0 : Int) - 4 * value (2 ^ w) a1 + 2 * value (2 ^ w) a2 - value (2 ^ w) a3)
    ⟨c3, by rw [ml, hN, mv]; simp only [Op.apply]; omega⟩ (by rw [ml, hN]; omega)
  refine ⟨?_, sv, ss, rl, by rw [sl, ml], rL, sL⟩
  have rlt := value_lt rL
  rw [rl, hN] at rlt
  exact exact_int (N := N) rlt (by omega) (by omega) ⟨c4, by rw [rv]; simp only [Op.apply]; omega⟩

/-- **`at_two` gives the value at 2.** -/
theorem atTwo_right {w k : Nat} (hw : 5 ≤ w) {a0 a1 a2 a3 : List Nat} (L0 : Limbs (2 ^ w) a0) (L1 : Limbs (2 ^ w) a1) (L2 : Limbs (2 ^ w) a2)
    (L3 : Limbs (2 ^ w) a3) (l0 : a0.length = k) (l1 : a1.length = k) (l2 : a2.length = k) (l3 : a3.length ≤ k) :
    (value (2 ^ w) (atTwo w k a0 a1 a2 a3) : Int) = value (2 ^ w) a0 + 2 * value (2 ^ w) a1 + 4 * value (2 ^ w) a2 + 8 * value (2 ^ w) a3
      ∧ (atTwo w k a0 a1 a2 a3).length = k + 1 ∧ Limbs (2 ^ w) (atTwo w k a0 a1 a2 a3) := by
  have b0 := part_lt L0 (by omega : a0.length ≤ k)
  have b1 := part_lt L1 (by omega : a1.length ≤ k)
  have b2 := part_lt L2 (by omega : a2.length ≤ k)
  have b3 := part_lt L3 l3
  have big := room_up hw k
  obtain ⟨pv, pl, pL⟩ := paddedPart (k := k) L3 l3
  simp only [atTwo]
  generalize a3 ++ List.replicate (k + 1 - a3.length) 0 = p at *
  obtain ⟨⟨c1, v1⟩, t1l, t1L⟩ := combined_mod .plus (R := 1) (X := 0) (by omega) (by omega) pL L2 (by omega)
    (u := (value (2 ^ w) a3 : Int)) (v := (value (2 ^ w) a2 : Int)) ⟨0, by rw [pv]; simp⟩ ⟨0, by simp⟩
  rw [pl] at v1 t1l
  generalize combined w 1 0 .plus p a2 = t1 at *
  obtain ⟨⟨c2, v2⟩, t2l, t2L⟩ := combined_mod .plus (R := 1) (X := 0) (by omega) (by omega) t1L L1 (by omega)
    (u := 2 * (value (2 ^ w) a3 : Int) + value (2 ^ w) a2) (v := (value (2 ^ w) a1 : Int))
    ⟨c1, by rw [t1l, v1]; simp only [Op.apply]; omega⟩ ⟨0, by simp⟩
  rw [t1l] at v2 t2l
  generalize combined w 1 0 .plus t1 a1 = t2 at *
  obtain ⟨⟨c3, v3⟩, t3l, t3L⟩ := combined_mod .plus (R := 1) (X := 0) (by omega) (by omega) t2L L0 (by omega)
    (u := 4 * (value (2 ^ w) a3 : Int) + 2 * value (2 ^ w) a2 + value (2 ^ w) a1) (v := (value (2 ^ w) a0 : Int))
    ⟨c2, by rw [t2l, v2]; simp only [Op.apply]; omega⟩ ⟨0, by simp⟩
  rw [t2l] at v3 t3l
  generalize combined w 1 0 .plus t2 a0 = t3 at *
  generalize hK : (2 ^ w) ^ k = K at *
  generalize hN : (2 ^ w) ^ (k + 1) = N at *
  refine ⟨?_, t3l, t3L⟩
  have rlt := value_lt t3L
  rw [t3l, hN] at rlt
  exact exact_int (N := N) rlt (by omega) (by omega) ⟨c3, by rw [v3]; simp only [Op.apply]; omega⟩

/-- `toom44`'s values of one number: at 1 and −1 (`at_one`), at 1/2 and −1/2 times 8 (`at_half`), the values at −1 and −1/2 as their absolute values
with whether they're below 0, and at 2 (`at_two`), of the number's quarters (`quarters`). -/
structure Values4 where
  one : List Nat
  minusOne : List Nat
  belowOne : Bool
  half : List Nat
  minusHalf : List Nat
  belowHalf : Bool
  two : List Nat

def values4 (w k : Nat) (a : List Nat) : Values4 :=
  let a0 := a.take k
  let a1 := (a.drop k).take k
  let a2 := (a.drop (2 * k)).take k
  let a3 := a.drop (3 * k)
  let o := atOne w a0 a1 a2 a3
  let h := atHalf w k a0 a1 a2 a3
  ⟨o.1, o.2.1, o.2.2, h.1, h.2.1, h.2.2, atTwo w k a0 a1 a2 a3⟩

/-- **`toom44`'s values of a number of more than `3k` and at most `4k` limbs.** -/
theorem values4_right {k : Nat} {a : List Nat} (ha : Limbs (2 ^ 64) a) (hk : 3 * k < a.length) (hk' : a.length ≤ 4 * k) :
    let v := values4 64 k a
    let A0 := (value (2 ^ 64) (a.take k) : Int)
    let A1 := (value (2 ^ 64) ((a.drop k).take k) : Int)
    let A2 := (value (2 ^ 64) ((a.drop (2 * k)).take k) : Int)
    let A3 := (value (2 ^ 64) (a.drop (3 * k)) : Int)
    let e := A0 - A1 + A2 - A3
    let f := 8 * A0 - 4 * A1 + 2 * A2 - A3
    (value (2 ^ 64) v.one : Int) = A0 + A1 + A2 + A3 ∧ (value (2 ^ 64) v.minusOne : Int) = (if e < 0 then -e else e) ∧ v.belowOne = decide (e < 0)
      ∧ (value (2 ^ 64) v.half : Int) = 8 * A0 + 4 * A1 + 2 * A2 + A3 ∧ (value (2 ^ 64) v.minusHalf : Int) = (if f < 0 then -f else f)
      ∧ v.belowHalf = decide (f < 0) ∧ (value (2 ^ 64) v.two : Int) = A0 + 2 * A1 + 4 * A2 + 8 * A3
      ∧ v.one.length = k + 1 ∧ v.minusOne.length = k + 1 ∧ v.half.length = k + 1 ∧ v.minusHalf.length = k + 1 ∧ v.two.length = k + 1
      ∧ Limbs (2 ^ 64) v.one ∧ Limbs (2 ^ 64) v.minusOne ∧ Limbs (2 ^ 64) v.half ∧ Limbs (2 ^ 64) v.minusHalf ∧ Limbs (2 ^ 64) v.two := by
  have l0 : (a.take k).length = k := by simp; omega
  have l1 : ((a.drop k).take k).length = k := by simp; omega
  have l2 : ((a.drop (2 * k)).take k).length = k := by simp; omega
  have l3 : (a.drop (3 * k)).length ≤ k := by simp; omega
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := atOne_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k)
    (ha.drop (3 * k)) l0 l1 (Nat.le_of_eq l2) l3
  obtain ⟨h1, hm, hs, hl1, hlm, hL1, hLm⟩ := atHalf_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k)
    (ha.drop (3 * k)) l0 l1 l2 l3
  obtain ⟨t2, tl, tL⟩ := atTwo_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k)
    (ha.drop (3 * k)) l0 l1 l2 l3
  exact ⟨o1, om, os, h1, hm, hs, t2, ol1, olm, hl1, hlm, tl, oL1, oLm, hL1, hLm, tL⟩

/-- `toom44`'s seven products: at 2, 1, −1, 1/2 and −1/2 (`interpolate`'s order), and those of the lowest and of the highest quarters; and whether the
values at −1 and at −1/2 of the product are below 0 (a square's aren't). -/
def toom4Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (same : Bool) (k : Nat) (a b : List Nat) :
    List (List Nat) × Bool × Bool :=
  let x := values4 w k a
  let y := if same then x else values4 w k b
  ([mul same x.two y.two, mul same x.one y.one, mul same x.minusOne y.minusOne, mul same x.half y.half, mul same x.minusHalf y.minusHalf,
    mul same (a.take k) (b.take k), mul same (a.drop (3 * k)) (b.drop (3 * k))],
    !same && x.belowOne != y.belowOne, !same && x.belowHalf != y.belowHalf)

/-- `interpolate`'s last lines: the products at 0 and ∞ where they go, the coefficients `c2` and `c4` beside them, and `c1`, `c3` and `c5` added. -/
def recompose4 (w k : Nat) (v : List (List Nat)) : List Nat :=
  let c2 := v.getD 3 []
  let c4 := v.getD 1 []
  let r := v.getD 5 [] ++ c2.take (2 * k) ++ c4.take (2 * k) ++ v.getD 6 []
  let r := addAt (2 ^ w) (addAt (2 ^ w) r (4 * k) (c2.drop (2 * k))) (6 * k) (c4.drop (2 * k))
  addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) r k (v.getD 4 [])) (3 * k) (v.getD 2 [])) (5 * k) (v.getD 0 [])

/-- `toom44`: the products, the steps that find the coefficients from them (`interpolate`), and the coefficients where they go. -/
def toom4 (w : Nat) : Way := fun mul same a b =>
  let k := (a.length + 3) / 4
  let p := toom4Products w mul same k a b
  let v := exec w p.1 (toom4Steps p.2.1 p.2.2)
  recompose4 w k (v.take 5 ++ p.1.drop 5)

/-- The coefficients of the product of two numbers' quarters. -/
def coeffs4 (β k : Nat) (a b : List Nat) : List Nat :=
  let a0 := value β (a.take k)
  let a1 := value β ((a.drop k).take k)
  let a2 := value β ((a.drop (2 * k)).take k)
  let a3 := value β (a.drop (3 * k))
  let b0 := value β (b.take k)
  let b1 := value β ((b.drop k).take k)
  let b2 := value β ((b.drop (2 * k)).take k)
  let b3 := value β (b.drop (3 * k))
  [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0, a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0, a1 * b3 + a2 * b2 + a3 * b1, a2 * b3 + a3 * b2,
    a3 * b3]

/-- The coefficients of the product of two numbers' quarters, as numbers. -/
abbrev cs4 (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) : List Nat :=
  [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0, A1 * B3 + A2 * B2 + A3 * B1, A2 * B3 + A3 * B2,
    A3 * B3]

theorem form4_two (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    ((A0 : Int) + 2 * A1 + 4 * A2 + 8 * A3) * ((B0 : Int) + 2 * B1 + 4 * B2 + 8 * B3)
      = Form.eval [1, 2, 4, 8, 16, 32, 64] (cs4 A0 A1 A2 A3 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; grind

theorem form4_one (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    ((A0 : Int) + A1 + A2 + A3) * ((B0 : Int) + B1 + B2 + B3) = Form.eval [1, 1, 1, 1, 1, 1, 1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; grind

theorem form4_minus (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    ((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1 + B2 - B3) = Form.eval [1, -1, 1, -1, 1, -1, 1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3)
      ∧ -(((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1 + B2 - B3)) = Form.eval [-1, 1, -1, 1, -1, 1, -1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form4_half (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    (8 * (A0 : Int) + 4 * A1 + 2 * A2 + A3) * (8 * (B0 : Int) + 4 * B1 + 2 * B2 + B3)
      = Form.eval [64, 32, 16, 8, 4, 2, 1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; grind

theorem form4_minusHalf (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    (8 * (A0 : Int) - 4 * A1 + 2 * A2 - A3) * (8 * (B0 : Int) - 4 * B1 + 2 * B2 - B3)
        = Form.eval [64, -32, 16, -8, 4, -2, 1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3)
      ∧ -((8 * (A0 : Int) - 4 * A1 + 2 * A2 - A3) * (8 * (B0 : Int) - 4 * B1 + 2 * B2 - B3))
        = Form.eval [-64, 32, -16, 8, -4, 2, -1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form4_ends (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0, 0, 0] (cs4 A0 A1 A2 A3 B0 B1 B2 B3)
      ∧ ((A3 * B3 : Nat) : Int) = Form.eval [0, 0, 0, 0, 0, 0, 1] (cs4 A0 A1 A2 A3 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- What's said of seven numbers, five working ones and two read, given what's said of each. -/
theorem holds_seven {w L : Nat} {c : List Nat} {p0 p1 p2 p3 p4 p5 p6 : List Nat} {f0 f1 f2 f3 f4 f5 f6 : Form}
    (h0 : p0.length = L ∧ Limbs (2 ^ w) p0 ∧ f0.length = c.length ∧ (value (2 ^ w) p0 : Int) = f0.eval c)
    (h1 : p1.length = L ∧ Limbs (2 ^ w) p1 ∧ f1.length = c.length ∧ (value (2 ^ w) p1 : Int) = f1.eval c)
    (h2 : p2.length = L ∧ Limbs (2 ^ w) p2 ∧ f2.length = c.length ∧ (value (2 ^ w) p2 : Int) = f2.eval c)
    (h3 : p3.length = L ∧ Limbs (2 ^ w) p3 ∧ f3.length = c.length ∧ (value (2 ^ w) p3 : Int) = f3.eval c)
    (h4 : p4.length = L ∧ Limbs (2 ^ w) p4 ∧ f4.length = c.length ∧ (value (2 ^ w) p4 : Int) = f4.eval c)
    (h5 : p5.length ≤ L ∧ Limbs (2 ^ w) p5 ∧ f5.length = c.length ∧ (value (2 ^ w) p5 : Int) = f5.eval c)
    (h6 : p6.length ≤ L ∧ Limbs (2 ^ w) p6 ∧ f6.length = c.length ∧ (value (2 ^ w) p6 : Int) = f6.eval c) :
    Holds w 5 L c [p0, p1, p2, p3, p4, p5, p6] [f0, f1, f2, f3, f4, f5, f6] := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
    · exact h4.2.2.1
    · exact h5.2.2.1
    · exact h6.2.2.1
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
    · exact h5.2.1
    · exact h6.2.1
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0.1, 0, by show (value (2 ^ w) p0 : Int) = f0.eval c + 0 * _; rw [h0.2.2.2]; simp⟩
    · exact ⟨h1.1, 0, by show (value (2 ^ w) p1 : Int) = f1.eval c + 0 * _; rw [h1.2.2.2]; simp⟩
    · exact ⟨h2.1, 0, by show (value (2 ^ w) p2 : Int) = f2.eval c + 0 * _; rw [h2.2.2.2]; simp⟩
    · exact ⟨h3.1, 0, by show (value (2 ^ w) p3 : Int) = f3.eval c + 0 * _; rw [h3.2.2.2]; simp⟩
    · exact ⟨h4.1, 0, by show (value (2 ^ w) p4 : Int) = f4.eval c + 0 * _; rw [h4.2.2.2]; simp⟩
  · intro i hi hb
    simp only [List.length_cons, List.length_nil] at hb
    rcases (by omega : i = 5 ∨ i = 6) with rfl | rfl
    · exact ⟨h5.1, h5.2.2.2⟩
    · exact ⟨h6.1, h6.2.2.2⟩

/-- **`toom44`'s products are the values of the forms** that the steps start from, at the coefficients of the product. -/
theorem toom4Products_right {mul : Bool → List Nat → List Nat → List Nat} {same : Bool} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (hs : same = true → a = b) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (bl : b.length ≤ a.length) (k3 : 3 * k < b.length) (k4 : a.length ≤ 4 * k) :
    let P := toom4Products 64 mul same k a b
    Holds 64 5 (2 * k + 2) (coeffs4 (2 ^ 64) k a b) P.1 (toom4Forms P.2.1 P.2.2)
      ∧ (P.1.getD 5 []).length = 2 * k ∧ (P.1.getD 6 []).length = a.length + b.length - 6 * k := by
  have pa0 : (a.take k).length = k := by simp; omega
  have pb0 : (b.take k).length = k := by simp; omega
  have pa3 : (a.drop (3 * k)).length = a.length - 3 * k := by simp
  have pb3 : (b.drop (3 * k)).length = b.length - 3 * k := by simp
  obtain ⟨v5, l5, L5⟩ := hm same (a.take k) (b.take k) (fun h => by rw [hs h]) (ha.take k) (hb.take k) (by omega) (by omega)
  obtain ⟨v6, l6, L6⟩ := hm same (a.drop (3 * k)) (b.drop (3 * k)) (fun h => by rw [hs h]) (ha.drop _) (hb.drop _) (by omega) (by omega)
  have l5' : (mul same (a.take k) (b.take k)).length = 2 * k := by rw [l5, pa0, pb0]; omega
  have l6' : (mul same (a.drop (3 * k)) (b.drop (3 * k))).length ≤ 2 * k + 2 := by rw [l6, pa3, pb3]; omega
  have l6'' : (mul same (a.drop (3 * k)) (b.drop (3 * k))).length = a.length + b.length - 6 * k := by rw [l6, pa3, pb3]; omega
  have l5'' : (mul same (a.take k) (b.take k)).length ≤ 2 * k + 2 := by rw [l5']; omega
  clear l5 l6 pa0 pb0 pa3 pb3
  have xa := values4_right ha (by omega) k4
  have xb := values4_right hb k3 (by omega)
  have exy : same = true → values4 64 k a = values4 64 k b := fun h => by rw [hs h]
  have eab : same = true → value (2 ^ 64) (a.take k) = value (2 ^ 64) (b.take k) ∧ value (2 ^ 64) ((a.drop k).take k) = value (2 ^ 64) ((b.drop k).take k)
      ∧ value (2 ^ 64) ((a.drop (2 * k)).take k) = value (2 ^ 64) ((b.drop (2 * k)).take k)
      ∧ value (2 ^ 64) (a.drop (3 * k)) = value (2 ^ 64) (b.drop (3 * k)) := fun h => by rw [hs h]; exact ⟨rfl, rfl, rfl, rfl⟩
  have ey : (if same = true then values4 64 k a else values4 64 k b) = values4 64 k b := by
    split
    · rename_i h; rw [hs h]
    · rfl
  simp only [toom4Products, ey, coeffs4]
  generalize values4 64 k a = x at *
  generalize values4 64 k b = y at *
  obtain ⟨x1, xm, xs, xh, xmh, xhs, x2, xl1, xlm, xlh, xlmh, xl2, xL1, xLm, xLh, xLmh, xL2⟩ := xa
  obtain ⟨y1, ym, ys, yh, ymh, yhs, y2, yl1, ylm, ylh, ylmh, yl2, yL1, yLm, yLh, yLmh, yL2⟩ := xb
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm same x.two y.two (fun h => by rw [exy h]) xL2 yL2 (Nat.le_of_eq (by rw [xl2, yl2])) (Nat.le_of_eq xl2)
  obtain ⟨v1, l1, L1⟩ := hm same x.one y.one (fun h => by rw [exy h]) xL1 yL1 (Nat.le_of_eq (by rw [xl1, yl1])) (Nat.le_of_eq xl1)
  obtain ⟨v2, l2, L2⟩ := hm same x.minusOne y.minusOne (fun h => by rw [exy h]) xLm yLm (Nat.le_of_eq (by rw [xlm, ylm])) (Nat.le_of_eq xlm)
  obtain ⟨v3, l3, L3⟩ := hm same x.half y.half (fun h => by rw [exy h]) xLh yLh (Nat.le_of_eq (by rw [xlh, ylh])) (Nat.le_of_eq xlh)
  obtain ⟨v4, l4, L4⟩ := hm same x.minusHalf y.minusHalf (fun h => by rw [exy h]) xLmh yLmh (Nat.le_of_eq (by rw [xlmh, ylmh])) (Nat.le_of_eq xlmh)
  rw [xl2, yl2, kk] at l0
  rw [xl1, yl1, kk] at l1
  rw [xlm, ylm, kk] at l2
  rw [xlh, ylh, kk] at l3
  rw [xlmh, ylmh, kk] at l4
  generalize mul same x.two y.two = q0 at *
  generalize mul same x.one y.one = q1 at *
  generalize mul same x.minusOne y.minusOne = q2 at *
  generalize mul same x.half y.half = q3 at *
  generalize mul same x.minusHalf y.minusHalf = q4 at *
  generalize mul same (a.take k) (b.take k) = q5 at *
  generalize mul same (a.drop (3 * k)) (b.drop (3 * k)) = q6 at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) ((a.drop (2 * k)).take k) = A2 at *
  generalize value (2 ^ 64) (a.drop (3 * k)) = A3 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) ((b.drop (2 * k)).take k) = B2 at *
  generalize value (2 ^ 64) (b.drop (3 * k)) = B3 at *
  refine ⟨?_, l5', l6''⟩
  apply holds_seven
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [x2, y2]; exact form4_two A0 A1 A2 A3 B0 B1 B2 B3
  · refine ⟨l1, L1, rfl, ?_⟩
    rw [v1]; push_cast; rw [x1, y1]; exact form4_one A0 A1 A2 A3 B0 B1 B2 B3
  · refine ⟨l2, L2, by split <;> rfl, ?_⟩
    rw [v2]; push_cast; rw [xm, ym, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xs, ys]
      by_cases hc : (decide ((A0 : Int) - A1 + A2 - A3 < 0) != decide ((B0 : Int) - B1 + B2 - B3 < 0)) = true
      · simp only [hc, ite_true]; exact (form4_minus A0 A1 A2 A3 B0 B1 B2 B3).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form4_minus A0 A1 A2 A3 B0 B1 B2 B3).1
    · obtain ⟨e0, e1, e2, e3⟩ := eab rfl
      subst e0 e1 e2 e3
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form4_minus A0 A1 A2 A3 A0 A1 A2 A3).1
  · refine ⟨l3, L3, rfl, ?_⟩
    rw [v3]; push_cast; rw [xh, yh]; exact form4_half A0 A1 A2 A3 B0 B1 B2 B3
  · refine ⟨l4, L4, by split <;> rfl, ?_⟩
    rw [v4]; push_cast; rw [xmh, ymh, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xhs, yhs]
      by_cases hc : (decide (8 * (A0 : Int) - 4 * A1 + 2 * A2 - A3 < 0) != decide (8 * (B0 : Int) - 4 * B1 + 2 * B2 - B3 < 0)) = true
      · simp only [hc, ite_true]; exact (form4_minusHalf A0 A1 A2 A3 B0 B1 B2 B3).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form4_minusHalf A0 A1 A2 A3 B0 B1 B2 B3).1
    · obtain ⟨e0, e1, e2, e3⟩ := eab rfl
      subst e0 e1 e2 e3
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form4_minusHalf A0 A1 A2 A3 A0 A1 A2 A3).1
  · refine ⟨l5'', L5, rfl, ?_⟩
    rw [v5]; exact (form4_ends A0 A1 A2 A3 B0 B1 B2 B3).1
  · refine ⟨l6', L6, rfl, ?_⟩
    rw [v6]; exact (form4_ends A0 A1 A2 A3 B0 B1 B2 B3).2

/-- The sum that `interpolate`'s last lines make. -/
theorem recompose4_sum {F R4 R3 R2 R1 R U0 U1 U2 U3 U4 U5 U6 T2 T4 D2 D4 K P c1 c2 c3 c4 c5 : Int}
    (rv : R = U5 + K ^ 2 * T2 + K ^ 4 * T4 + K ^ 6 * U6) (a1 : R1 = R + K ^ 4 * D2 + c1 * P) (a2 : R2 = R1 + K ^ 6 * D4 + c2 * P)
    (a3 : R3 = R2 + K * U4 + c3 * P) (a4 : R4 = R3 + K ^ 3 * U2 + c4 * P) (a5 : F = R4 + K ^ 5 * U0 + c5 * P)
    (cut2 : U3 = T2 + K ^ 2 * D2) (cut4 : U1 = T4 + K ^ 2 * D4) :
    F = U5 + K * U4 + K ^ 2 * U3 + K ^ 3 * U2 + K ^ 4 * U1 + K ^ 5 * U0 + K ^ 6 * U6 + (c1 + c2 + c3 + c4 + c5) * P := by
  subst rv a1 a2 a3 a4 a5 cut2 cut4; grind

/-- **`interpolate`'s last lines put the coefficients where they go,** modulo `β^N` for the product's `N` limbs. -/
theorem recompose4_right {w k N : Nat} (hw : 0 < w) {v : List (List Nat)} {C0 C1 C2 C3 C4 C5 C6 : Nat} (hN : 6 * k ≤ N)
    (e0 : (v.getD 0 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 0 []) ∧ value (2 ^ w) (v.getD 0 []) = C5)
    (e1 : (v.getD 1 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 1 []) ∧ value (2 ^ w) (v.getD 1 []) = C4)
    (e2 : (v.getD 2 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 2 []) ∧ value (2 ^ w) (v.getD 2 []) = C3)
    (e3 : (v.getD 3 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 3 []) ∧ value (2 ^ w) (v.getD 3 []) = C2)
    (e4 : (v.getD 4 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 4 []) ∧ value (2 ^ w) (v.getD 4 []) = C1)
    (e5 : (v.getD 5 []).length = 2 * k ∧ Limbs (2 ^ w) (v.getD 5 []) ∧ value (2 ^ w) (v.getD 5 []) = C0)
    (e6 : (v.getD 6 []).length = N - 6 * k ∧ Limbs (2 ^ w) (v.getD 6 []) ∧ value (2 ^ w) (v.getD 6 []) = C6) :
    (∃ c : Int, (value (2 ^ w) (recompose4 w k v) : Int)
        = C0 + ((2 ^ w) ^ k : Nat) * C1 + ((2 ^ w) ^ k : Nat) ^ 2 * C2 + ((2 ^ w) ^ k : Nat) ^ 3 * C3 + ((2 ^ w) ^ k : Nat) ^ 4 * C4
          + ((2 ^ w) ^ k : Nat) ^ 5 * C5 + ((2 ^ w) ^ k : Nat) ^ 6 * C6 + c * ((2 ^ w) ^ N : Nat))
      ∧ (recompose4 w k v).length = N ∧ Limbs (2 ^ w) (recompose4 w k v) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [recompose4]
  generalize v.getD 0 [] = u0 at *
  generalize v.getD 1 [] = u1 at *
  generalize v.getD 2 [] = u2 at *
  generalize v.getD 3 [] = u3 at *
  generalize v.getD 4 [] = u4 at *
  generalize v.getD 5 [] = u5 at *
  generalize v.getD 6 [] = u6 at *
  obtain ⟨l0, L0, v0⟩ := e0
  obtain ⟨l1, L1, v1⟩ := e1
  obtain ⟨l2, L2, v2⟩ := e2
  obtain ⟨l3, L3, v3⟩ := e3
  obtain ⟨l4, L4, v4⟩ := e4
  obtain ⟨l5, L5, v5⟩ := e5
  obtain ⟨l6, L6, v6⟩ := e6
  have t3 : (u3.take (2 * k)).length = 2 * k := by simp; omega
  have t1 : (u1.take (2 * k)).length = 2 * k := by simp; omega
  have cut2 := value_take_drop (β := 2 ^ w) u3 (2 * k)
  have cut4 := value_take_drop (β := 2 ^ w) u1 (2 * k)
  rw [t3] at cut2
  rw [t1] at cut4
  have rl : (u5 ++ u3.take (2 * k) ++ u1.take (2 * k) ++ u6).length = N := by simp only [List.length_append, l5, t3, t1, l6]; omega
  have rL : Limbs (2 ^ w) (u5 ++ u3.take (2 * k) ++ u1.take (2 * k) ++ u6) :=
    Limbs.append.2 ⟨Limbs.append.2 ⟨Limbs.append.2 ⟨L5, L3.take _⟩, L1.take _⟩, L6⟩
  have rv : value (2 ^ w) (u5 ++ u3.take (2 * k) ++ u1.take (2 * k) ++ u6)
      = value (2 ^ w) u5 + (2 ^ w) ^ (2 * k) * value (2 ^ w) (u3.take (2 * k)) + (2 ^ w) ^ (4 * k) * value (2 ^ w) (u1.take (2 * k))
        + (2 ^ w) ^ (6 * k) * value (2 ^ w) u6 := by
    rw [value_append, value_append, value_append]
    simp only [List.length_append, l5, t3, t1]
    rw [show 2 * k + 2 * k = 4 * k by omega, show 4 * k + 2 * k = 6 * k by omega]
  generalize u5 ++ u3.take (2 * k) ++ u1.take (2 * k) ++ u6 = r at *
  obtain ⟨⟨c1, a1⟩, al1, aL1⟩ := addAt_mod h1 rL (L3.drop (2 * k)) (by omega : 4 * k ≤ r.length)
  generalize addAt (2 ^ w) r (4 * k) (u3.drop (2 * k)) = r1 at *
  obtain ⟨⟨c2, a2⟩, al2, aL2⟩ := addAt_mod h1 aL1 (L1.drop (2 * k)) (by omega : 6 * k ≤ r1.length)
  generalize addAt (2 ^ w) r1 (6 * k) (u1.drop (2 * k)) = r2 at *
  obtain ⟨⟨c3, a3⟩, al3, aL3⟩ := addAt_mod h1 aL2 L4 (by omega : k ≤ r2.length)
  generalize addAt (2 ^ w) r2 k u4 = r3 at *
  obtain ⟨⟨c4, a4⟩, al4, aL4⟩ := addAt_mod h1 aL3 L2 (by omega : 3 * k ≤ r3.length)
  generalize addAt (2 ^ w) r3 (3 * k) u2 = r4 at *
  obtain ⟨⟨c5, a5⟩, al5, aL5⟩ := addAt_mod h1 aL4 L0 (by omega : 5 * k ≤ r4.length)
  refine ⟨⟨c1 + c2 + c3 + c4 + c5, ?_⟩, by omega, aL5⟩
  rw [al4, al3, al2, al1, rl] at a5
  rw [al3, al2, al1, rl] at a4
  rw [al2, al1, rl] at a3
  rw [al1, rl] at a2
  rw [rl] at a1
  have p2 : (2 ^ w) ^ (2 * k) = ((2 ^ w) ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have p3 : (2 ^ w) ^ (3 * k) = ((2 ^ w) ^ k) ^ 3 := by rw [show 3 * k = k * 3 by omega, Nat.pow_mul]
  have p4 : (2 ^ w) ^ (4 * k) = ((2 ^ w) ^ k) ^ 4 := by rw [show 4 * k = k * 4 by omega, Nat.pow_mul]
  have p5 : (2 ^ w) ^ (5 * k) = ((2 ^ w) ^ k) ^ 5 := by rw [show 5 * k = k * 5 by omega, Nat.pow_mul]
  have p6 : (2 ^ w) ^ (6 * k) = ((2 ^ w) ^ k) ^ 6 := by rw [show 6 * k = k * 6 by omega, Nat.pow_mul]
  rw [p2] at cut2 cut4 rv
  rw [p4] at rv a1
  rw [p6] at rv a2
  rw [p3] at a4
  rw [p5] at a5
  generalize (2 ^ w) ^ k = K at *
  generalize (2 ^ w) ^ N = P at *
  have cut2' : (value (2 ^ w) u3 : Int) = value (2 ^ w) (u3.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u3.drop (2 * k)) := by
    exact_mod_cast cut2
  have cut4' : (value (2 ^ w) u1 : Int) = value (2 ^ w) (u1.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u1.drop (2 * k)) := by
    exact_mod_cast cut4
  have rv' : (value (2 ^ w) r : Int) = value (2 ^ w) u5 + (K : Int) ^ 2 * value (2 ^ w) (u3.take (2 * k))
      + (K : Int) ^ 4 * value (2 ^ w) (u1.take (2 * k)) + (K : Int) ^ 6 * value (2 ^ w) u6 := by exact_mod_cast rv
  push_cast at a1 a2 a3 a4 a5 ⊢
  rw [← v0, ← v1, ← v2, ← v3, ← v4, ← v5, ← v6]
  exact recompose4_sum rv' a1 a2 a3 a4 a5 cut2' cut4'

/-- Seven numbers as a list of them. -/
theorem seven {α : Type} {l : List α} (h : l.length = 7) : ∃ x0 x1 x2 x3 x4 x5 x6, l = [x0, x1, x2, x3, x4, x5, x6] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6], _ => exact ⟨x0, x1, x2, x3, x4, x5, x6, rfl⟩

/-- The coefficients of the product of two numbers' quarters are below four times the square of a quarter's `β^k`. -/
theorem coeffs4_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 4 * k) (kb : b.length ≤ 4 * k) :
    ∀ x ∈ coeffs4 (2 ^ 64) k a b, x < 4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have a0 := part_lt (k := k) (ha.take k) (by simp only [List.length_take]; omega)
  have a1 := part_lt (k := k) ((ha.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a2 := part_lt (k := k) ((ha.drop (2 * k)).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a3 := part_lt (k := k) (ha.drop (3 * k)) (by simp only [List.length_drop]; omega)
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) ((hb.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b2 := part_lt (k := k) ((hb.drop (2 * k)).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b3 := part_lt (k := k) (hb.drop (3 * k)) (by simp only [List.length_drop]; omega)
  simp only [coeffs4]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) ((a.drop (2 * k)).take k) = A2 at *
  generalize value (2 ^ 64) (a.drop (3 * k)) = A3 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) ((b.drop (2 * k)).take k) = B2 at *
  generalize value (2 ^ 64) (b.drop (3 * k)) = B3 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0; have := m a0 b3
  have := m a1 b2; have := m a2 b1; have := m a3 b0; have := m a1 b3; have := m a2 b2; have := m a3 b1; have := m a2 b3
  have := m a3 b2; have := m a3 b3
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Room for Toom-4's exact divisions. -/
theorem room4 (k : Nat) : 4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) * (2 ^ 128 / 4) ≤ (2 ^ 64) ^ (2 * k + 2) := by
  rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide,
    show (2 : Nat) ^ 128 / 4 = 2 ^ 126 by decide]
  generalize (2 ^ 64) ^ k = K
  have h : 4 * 2 ^ 126 ≤ (2 : Nat) ^ 128 := by decide
  have := Nat.mul_le_mul_left (K * K) h
  rw [Nat.mul_comm 4 (K * K), Nat.mul_assoc]
  exact this

/-- The four parts of a number of Toom-4, as numbers. -/
theorem quarters {β : Nat} {a : List Nat} {k : Nat} (hk : 3 * k ≤ a.length) :
    value β a = value β (a.take k) + β ^ k * value β ((a.drop k).take k) + β ^ (2 * k) * value β ((a.drop (2 * k)).take k)
      + β ^ (3 * k) * value β (a.drop (3 * k)) := by
  have c1 := value_take_drop (β := β) a k
  have c2 := value_take_drop (β := β) (a.drop k) k
  have c3 := value_take_drop (β := β) (a.drop (2 * k)) k
  rw [List.drop_drop, show k + k = 2 * k by omega] at c2
  rw [List.drop_drop, show 2 * k + k = 3 * k by omega] at c3
  have l1 : (a.take k).length = k := by simp; omega
  have l2 : ((a.drop k).take k).length = k := by simp; omega
  have l3 : ((a.drop (2 * k)).take k).length = k := by simp; omega
  rw [l1] at c1
  rw [l2] at c2
  rw [l3] at c3
  have q2 : β ^ (2 * k) = β ^ k * β ^ k := by rw [show 2 * k = k + k by omega, Nat.pow_add]
  have q3 : β ^ (3 * k) = β ^ k * β ^ k * β ^ k := by rw [show 3 * k = k + k + k by omega, Nat.pow_add, Nat.pow_add]
  rw [c1, c2, c3, q2, q3]
  generalize β ^ k = K
  generalize value β (a.take k) = A0
  generalize value β ((a.drop k).take k) = A1
  generalize value β ((a.drop (2 * k)).take k) = A2
  generalize value β (a.drop (3 * k)) = A3
  grind

/-- The product of two numbers by the coefficients of their quarters' product. -/
theorem coeffs4_sum {β k : Nat} {a b : List Nat} (ka : 3 * k ≤ a.length) (kb : 3 * k ≤ b.length) :
    (coeffs4 β k a b).getD 0 0 + β ^ k * (coeffs4 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs4 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs4 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs4 β k a b).getD 4 0 + (β ^ k) ^ 5 * (coeffs4 β k a b).getD 5 0
      + (β ^ k) ^ 6 * (coeffs4 β k a b).getD 6 0 = value β a * value β b := by
  have p2 : β ^ (2 * k) = (β ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have p3 : β ^ (3 * k) = (β ^ k) ^ 3 := by rw [show 3 * k = k * 3 by omega, Nat.pow_mul]
  rw [quarters ka, quarters kb, p2, p3]
  show _ = _
  simp only [coeffs4, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (a.take k) = A0
  generalize value β ((a.drop k).take k) = A1
  generalize value β ((a.drop (2 * k)).take k) = A2
  generalize value β (a.drop (3 * k)) = A3
  generalize value β (b.take k) = B0
  generalize value β ((b.drop k).take k) = B1
  generalize value β ((b.drop (2 * k)).take k) = B2
  generalize value β (b.drop (3 * k)) = B3
  grind

/-- **`toom44` is the product,** for numbers of which the shorter one has a top quarter. -/
theorem toom4_right : Gives (2 ^ 64) 4 (toom4 64) := by
  intro mul same a b hm hs ha hb bl big
  have e1 : a.length + 4 - 1 = a.length + 3 := by omega
  rw [e1] at hm big
  simp only [show (4 : Nat) - 1 = 3 from rfl] at big
  simp only [toom4]
  generalize hk : (a.length + 3) / 4 = k at hm big ⊢
  have k4 : a.length ≤ 4 * k := by omega
  have bnd := coeffs4_lt (k := k) ha hb k4 (by omega)
  obtain ⟨H, l5, l6⟩ := toom4Products_right hm hs ha hb bl big k4
  have F := exec_right (by decide) (by decide) bnd (room4 k)
    (toom4Steps (toom4Products 64 mul same k a b).2.1 (toom4Products 64 mul same k a b).2.2) H (toom4Steps_right _ _)
  generalize toom4Products 64 mul same k a b = P at H F l5 l6 ⊢
  generalize exec 64 P.1 (toom4Steps P.2.1 P.2.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, hP⟩ := seven (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, hV⟩ := seven (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l5 l6 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4, v5, v6].take 5 ++ [p0, p1, p2, p3, p4, p5, p6].drop 5 = [v0, v1, v2, v3, v4, p5, p6] := rfl
  rw [ev]
  have cap : 4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room4 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 7) : (coeffs4 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs4 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs4]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 5) (by decide)) (by simp [coeffs4, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 4) (by decide)) (by simp [coeffs4, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 3) (by decide)) (by simp [coeffs4, Form.eval])
  obtain ⟨o3, ol3, oL3⟩ := F.out (i := 3) (by decide) (below (i := 2) (by decide)) (by simp [coeffs4, Form.eval])
  obtain ⟨o4, ol4, oL4⟩ := F.out (i := 4) (by decide) (below (i := 1) (by decide)) (by simp [coeffs4, Form.eval])
  obtain ⟨_, r5⟩ := H.read 5 (by decide) (by simp)
  obtain ⟨_, r6⟩ := H.read 6 (by decide) (by simp)
  have L5 := H.limbs 5 (by simp)
  have L6 := H.limbs 6 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 o3 ol3 oL3 o4 ol4 oL4 r5 r6 L5 L6 l5 l6
  have v5' : value (2 ^ 64) p5 = (coeffs4 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom4Forms P.2.1 P.2.2).getD 5 []).eval (coeffs4 (2 ^ 64) k a b) = (((coeffs4 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom4Forms, coeffs4, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r5; exact_mod_cast r5
  have v6' : value (2 ^ 64) p6 = (coeffs4 (2 ^ 64) k a b).getD 6 0 := by
    have e : ((toom4Forms P.2.1 P.2.2).getD 6 []).eval (coeffs4 (2 ^ 64) k a b) = (((coeffs4 (2 ^ 64) k a b).getD 6 0 : Nat) : Int) := by
      simp only [toom4Forms, coeffs4, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r6; exact_mod_cast r6
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose4_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, v3, v4, p5, p6]) (by decide)
    (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨ol3, oL3, o3⟩ ⟨ol4, oL4, o4⟩ ⟨l5, L5, v5'⟩ ⟨l6, L6, v6'⟩
  have t := coeffs4_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs4 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs4 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs4 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs4 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs4 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (coeffs4 (2 ^ 64) k a b).getD 5 0 = C5 at cv t
    generalize (coeffs4 (2 ^ 64) k a b).getD 6 0 = C6 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose4 64 k [v0, v1, v2, v3, v4, p5, p6]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 + K ^ 5 * C5 + K ^ 6 * C6 : Nat) : Int) = ((VA * VB : Nat) : Int) := by
      rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-6 -/

/-- Toom-6's steps on the products at 1, −1, 2, −2, 4, −4, 1/2, −1/2 (both times `2^10`) and 1/4 (times `4^10`), numbers 0 to 8, and those at 0 and ∞
(9 and 10), for the signs of the values at −1, −2, −4 and −1/2: each pair's sum and difference first (the coefficients of even and of odd powers), then the
even coefficients from four sums, and the odd ones from four differences and the value at 1/4 less its even part. `c1` to `c9` come out in 8, 0, 7, 2,
1, 6, 3, 4 and 5. -/
def toom6Steps (s1 s2 s4 sh : Bool) : List Step :=
  [if s1 then .add 1 0 else .comb 1 0 0 0 .less,
    .exact 1 1 1,
    .sub 0 1,
    if s2 then .add 3 2 else .comb 3 2 0 0 .less,
    .exact 3 2 1,
    .comb 2 3 0 1 .minus,
    if s4 then .add 5 4 else .comb 5 4 0 0 .less,
    .exact 5 3 1,
    .comb 4 5 0 2 .minus,
    if sh then .add 7 6 else .comb 7 6 0 0 .less,
    .exact 7 2 1,
    .comb 6 7 0 1 .minus,
    .sub 0 9,
    .sub 0 10,
    .sub 2 9,
    .comb 2 10 0 10 .minus,
    .exact 2 2 1,
    .sub 4 9,
    .comb 4 10 0 20 .minus,
    .exact 4 4 1,
    .comb 6 9 0 10 .minus,
    .sub 6 10,
    .exact 6 2 1,
    .sub 4 2,
    .exact 4 2 3,
    .sub 2 0,
    .exact 2 0 3,
    .sub 4 2,
    .exact 4 0 15,
    .comb 6 0 0 6 .less,
    .comb 6 2 0 5 .less,
    .comb 6 2 0 4 .plus,
    .exact 6 0 15,
    .exact 6 0 3,
    .sub 6 4,
    .exact 6 0 3,
    .sub 4 6,
    .odd 4 21,
    .subMul 2 6 5,
    .subMul 2 4 21,
    .sub 0 2,
    .sub 0 6,
    .sub 0 4,
    .comb 8 9 0 20 .minus,
    .comb 8 0 0 16 .minus,
    .comb 8 2 0 12 .minus,
    .comb 8 6 0 8 .minus,
    .comb 8 4 0 4 .minus,
    .sub 8 10,
    .exact 8 2 1,
    .sub 5 3,
    .exact 5 2 3,
    .sub 3 1,
    .exact 3 0 3,
    .sub 8 7,
    .exact 8 2 3,
    .sub 7 1,
    .exact 7 0 3,
    .sub 5 3,
    .exact 5 0 15,
    .sub 8 7,
    .exact 8 0 15,
    .add 3 7,
    .add 5 8,
    .subMul 3 1 10,
    .exact 3 0 3,
    .comb 5 1 0 1 .minus,
    .comb 5 3 2 0 .minus,
    .subMul 5 3 18,
    .odd 5 945,
    .subMul 3 5 25,
    .exact 3 2 1,
    .sub 1 5,
    .sub 1 3,
    .subMul 7 1 5,
    .sub 7 3,
    .sub 8 1,
    .comb 8 7 0 2 .minus,
    .subMul 7 8 5,
    .odd 7 315,
    .addMul 8 7 59,
    .exact 8 0 17,
    .sub 5 8,
    .sub 3 7]


/-- The values of the product at the eleven points as forms in its coefficients `c0, …, c10` (at −1, −2, −4 and −1/2 their negations where they're below 0). -/
def toom6Forms (s1 s2 s4 sh : Bool) : List Form :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    if s1 then [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] else [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024],
    if s2 then [-1, 2, -4, 8, -16, 32, -64, 128, -256, 512, -1024] else [1, -2, 4, -8, 16, -32, 64, -128, 256, -512, 1024],
    [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576],
    if s4 then [-1, 4, -16, 64, -256, 1024, -4096, 16384, -65536, 262144, -1048576] else [1, -4, 16, -64, 256, -1024, 4096, -16384, 65536, -262144, 1048576],
    [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1],
    if sh then [-1024, 512, -256, 128, -64, 32, -16, 8, -4, 2, -1] else [1024, -512, 256, -128, 64, -32, 16, -8, 4, -2, 1],
    [1048576, 262144, 65536, 16384, 4096, 1024, 256, 64, 16, 4, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem toom6Steps_right (s1 s2 s4 sh : Bool) :
    run 64 9 (2 ^ 128 / 8) (toom6Forms s1 s2 s4 sh) (toom6Steps s1 s2 s4 sh)
      = some [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]] := by
  cases s1 <;> cases s2 <;> cases s4 <;> cases sh <;> decide

/-- `horner`: `t = p0` with zeros above it to `k + 1` limbs, then `t = t·2^S + p` for each part `p` after it (`combined`). -/
def horner (w S k : Nat) : List (List Nat) → List Nat
  | [] => List.replicate (k + 1) 0
  | p :: ps => ps.foldl (fun t q => combined w S 0 .plus t q) (p ++ List.replicate (k + 1 - p.length) 0)

/-- The number that `horner` makes from the parts' values. -/
def hornerSum (S : Nat) : Int → List Int → Int
  | v, [] => v
  | v, x :: xs => hornerSum S (2 ^ S * v + x) xs

theorem hornerFold_mod {w S k : Nat} (hS : S < w) (ps : List (List Nat)) {t : List Nat} {v : Int}
    (ht : Limbs (2 ^ w) t) (tl : t.length = k + 1) (tv : ∃ c : Int, (value (2 ^ w) t : Int) = v + c * ((2 ^ w) ^ (k + 1) : Nat))
    (hp : ∀ p ∈ ps, Limbs (2 ^ w) p ∧ p.length ≤ k + 1) :
    (∃ c : Int, (value (2 ^ w) (ps.foldl (fun t q => combined w S 0 .plus t q) t) : Int)
        = hornerSum S v (ps.map (fun p => (value (2 ^ w) p : Int))) + c * ((2 ^ w) ^ (k + 1) : Nat))
      ∧ (ps.foldl (fun t q => combined w S 0 .plus t q) t).length = k + 1 ∧ Limbs (2 ^ w) (ps.foldl (fun t q => combined w S 0 .plus t q) t) := by
  induction ps generalizing t v with
  | nil => exact ⟨tv, tl, ht⟩
  | cons p ps ih =>
    obtain ⟨pL, pl⟩ := hp p (by simp)
    obtain ⟨⟨c, cv⟩, cl, cL⟩ := combined_mod (w := w) (R := S) (X := 0) .plus hS (by omega) ht pL (by omega) (u := v)
      (v := (value (2 ^ w) p : Int)) (by rw [tl]; exact tv) ⟨0, by simp⟩
    rw [tl] at cv cl
    simp only [List.foldl_cons, List.map_cons, hornerSum]
    exact ih (t := combined w S 0 .plus t p) (v := 2 ^ S * v + value (2 ^ w) p) cL cl ⟨c, by rw [cv]; simp [Op.apply]⟩
      (fun q hq => hp q (by simp [hq]))

/-- **`horner` gives the parts' number,** where it fits in `k + 1` limbs. -/
theorem horner_right {w S k : Nat} (hS : S < w) {p : List Nat} {ps : List (List Nat)} (hp0 : Limbs (2 ^ w) p) (pl0 : p.length ≤ k)
    (hp : ∀ q ∈ ps, Limbs (2 ^ w) q ∧ q.length ≤ k + 1)
    (fits : hornerSum S (value (2 ^ w) p) (ps.map (fun p => (value (2 ^ w) p : Int))) < ((2 ^ w) ^ (k + 1) : Nat))
    (pos : 0 ≤ hornerSum S (value (2 ^ w) p) (ps.map (fun p => (value (2 ^ w) p : Int)))) :
    (value (2 ^ w) (horner w S k (p :: ps)) : Int) = hornerSum S (value (2 ^ w) p) (ps.map (fun p => (value (2 ^ w) p : Int)))
      ∧ (horner w S k (p :: ps)).length = k + 1 ∧ Limbs (2 ^ w) (horner w S k (p :: ps)) := by
  obtain ⟨zv, zl, zL⟩ := paddedPart (k := k) hp0 pl0
  obtain ⟨⟨c, hv⟩, hl, hL⟩ := hornerFold_mod hS ps zL zl (v := (value (2 ^ w) p : Int)) ⟨0, by rw [zv]; simp⟩ hp
  simp only [horner]
  refine ⟨?_, hl, hL⟩
  have lt := value_lt hL
  rw [hl] at lt
  exact exact_int lt pos fits ⟨c, hv⟩

/-- `pair::<A, A1, B>`: from `e` and `o`, `2^A·e + 2^B·o` and `|2^A·e − 2^B·o|`, and whether `2^A·e − 2^B·o` is below 0. -/
def evenOdd (w A A1 B : Nat) (e o : List Nat) : List Nat × List Nat × Bool :=
  let m := combined w B A .less o e
  let sg := sign w m
  (combined w A1 0 .minus e m, sg.1, sg.2)

/-- **`evenOdd` gives the sum and the difference,** where they fit. -/
theorem evenOdd_right {w A B k : Nat} (hA : A + 1 < w) (hB : B < w) {e o : List Nat} (he : Limbs (2 ^ w) e) (ho : Limbs (2 ^ w) o)
    (el : e.length = k + 1) (ol : o.length = k + 1) {E O : Nat} (ev : value (2 ^ w) e = E) (ov : value (2 ^ w) o = O)
    (fits : 2 * (2 ^ A * E + 2 ^ B * O) < (2 ^ w) ^ (k + 1)) :
    let v := evenOdd w A (A + 1) B e o
    let d := 2 ^ A * (E : Int) - 2 ^ B * O
    (value (2 ^ w) v.1 : Int) = 2 ^ A * (E : Int) + 2 ^ B * O ∧ (value (2 ^ w) v.2.1 : Int) = (if d < 0 then -d else d) ∧ v.2.2 = decide (d < 0)
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ Limbs (2 ^ w) v.1 ∧ Limbs (2 ^ w) v.2.1 := by
  simp only [evenOdd]
  have pA : (2 : Int) ^ (A + 1) * (E : Int) = 2 * (2 ^ A * (E : Int)) := by rw [Int.pow_succ]; grind
  have fI : 2 * ((2 : Int) ^ A * (E : Int) + 2 ^ B * (O : Int)) < (((2 ^ w) ^ (k + 1) : Nat) : Int) := by exact_mod_cast fits
  have X0 : (0 : Int) ≤ 2 ^ A * (E : Int) := by exact_mod_cast Nat.zero_le (2 ^ A * E)
  have Y0 : (0 : Int) ≤ 2 ^ B * (O : Int) := by exact_mod_cast Nat.zero_le (2 ^ B * O)
  obtain ⟨⟨c1, mv⟩, ml, mL⟩ := combined_mod .less (R := B) (X := A) hB (by omega) ho he (by omega) (u := (O : Int)) (v := (E : Int))
    ⟨0, by rw [ov]; simp⟩ ⟨0, by rw [ev]; simp⟩
  rw [ol] at mv ml
  generalize combined w B A .less o e = m at *
  obtain ⟨⟨c2, rv⟩, rl, rL⟩ := combined_mod .minus (R := A + 1) (X := 0) hA (by omega) he mL (by omega) (u := (E : Int))
    (v := 2 ^ A * (E : Int) - 2 ^ B * O) ⟨0, by rw [ev]; simp⟩ ⟨c1, by rw [el, mv]; simp only [Op.apply]⟩
  rw [el] at rv rl
  simp only [Op.apply] at mv rv
  rw [pA] at rv
  have mne : m ≠ [] := by intro h; rw [h] at ml; simp at ml
  generalize hN : (2 ^ w) ^ (k + 1) = N at *
  generalize (2 : Int) ^ A * (E : Int) = X at *
  generalize (2 : Int) ^ B * (O : Int) = Y at *
  obtain ⟨sv, ss, sl, sL⟩ := sign_right (by omega) mL mne (v := X - Y) ⟨c1, by rw [ml, hN, mv]⟩ (by rw [ml, hN]; omega)
  refine ⟨?_, sv, ss, rl, by rw [sl, ml], rL, sL⟩
  have rlt := value_lt rL
  rw [rl, hN] at rlt
  exact exact_int (N := N) rlt (by omega) (by omega) ⟨c2, by rw [rv]; omega⟩

/-- A pair of `toom66`'s values from three even parts and three odd ones, read from the top by `horner` with `2^S`, as `evenOdd` makes them. -/
theorem pointOf_right {w k S A B : Nat} (hw : 16 ≤ w) (hS : S ≤ 4) (hA : A ≤ 1) (hB : B ≤ 2) {p0 p1 p2 q0 q1 q2 : List Nat}
    (L0 : Limbs (2 ^ w) p0) (L1 : Limbs (2 ^ w) p1) (L2 : Limbs (2 ^ w) p2) (M0 : Limbs (2 ^ w) q0) (M1 : Limbs (2 ^ w) q1) (M2 : Limbs (2 ^ w) q2)
    (l0 : p0.length ≤ k) (l1 : p1.length ≤ k) (l2 : p2.length ≤ k) (m0 : q0.length ≤ k) (m1 : q1.length ≤ k) (m2 : q2.length ≤ k) :
    let v := evenOdd w A (A + 1) B (horner w S k [p0, p1, p2]) (horner w S k [q0, q1, q2])
    let E := 2 ^ (2 * S) * (value (2 ^ w) p0 : Int) + 2 ^ S * value (2 ^ w) p1 + value (2 ^ w) p2
    let O := 2 ^ (2 * S) * (value (2 ^ w) q0 : Int) + 2 ^ S * value (2 ^ w) q1 + value (2 ^ w) q2
    let d := 2 ^ A * E - 2 ^ B * O
    (value (2 ^ w) v.1 : Int) = 2 ^ A * E + 2 ^ B * O ∧ (value (2 ^ w) v.2.1 : Int) = (if d < 0 then -d else d) ∧ v.2.2 = decide (d < 0)
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ Limbs (2 ^ w) v.1 ∧ Limbs (2 ^ w) v.2.1 := by
  intro v E O d
  have K0 := part_lt L0 l0
  have K1 := part_lt L1 l1
  have K2 := part_lt L2 l2
  have J0 := part_lt M0 m0
  have J1 := part_lt M1 m1
  have J2 := part_lt M2 m2
  have hN : (2 ^ w) ^ (k + 1) = 2 ^ w * (2 ^ w) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have big : 65536 ≤ 2 ^ w := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) hw; simpa using this
  have pS : 2 ^ S ≤ 16 := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) hS; simpa using this
  have pS2 : 2 ^ (2 * S) = 2 ^ S * 2 ^ S := by rw [Nat.two_mul, Nat.pow_add]
  have pA : 2 ^ A ≤ 2 := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) hA; simpa using this
  have pB : 2 ^ B ≤ 4 := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) hB; simpa using this
  generalize hK : (2 ^ w) ^ k = K at *
  generalize hT : 2 ^ S = T at *
  have hT0 : 0 < T := by rw [← hT]; exact Nat.two_pow_pos S
  have hTi : (2 : Int) ^ S = T := by exact_mod_cast hT
  have hT2i : (2 : Int) ^ (2 * S) = T * T := by exact_mod_cast pS2
  -- the even part and the odd one, as numbers
  have eb : T * T * value (2 ^ w) p0 + T * value (2 ^ w) p1 + value (2 ^ w) p2 < 273 * K := by
    have : T * T * value (2 ^ w) p0 ≤ 256 * value (2 ^ w) p0 := Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul pS pS; omega)
    have : T * value (2 ^ w) p1 ≤ 16 * value (2 ^ w) p1 := Nat.mul_le_mul_right _ pS
    omega
  have ob : T * T * value (2 ^ w) q0 + T * value (2 ^ w) q1 + value (2 ^ w) q2 < 273 * K := by
    have : T * T * value (2 ^ w) q0 ≤ 256 * value (2 ^ w) q0 := Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul pS pS; omega)
    have : T * value (2 ^ w) q1 ≤ 16 * value (2 ^ w) q1 := Nat.mul_le_mul_right _ pS
    omega
  have hS' : S < w := by omega
  have parts : ∀ x ∈ [p1, p2], Limbs (2 ^ w) x ∧ x.length ≤ k + 1 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨L1, by omega⟩
    · exact ⟨L2, by omega⟩
  have parts' : ∀ x ∈ [q1, q2], Limbs (2 ^ w) x ∧ x.length ≤ k + 1 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨M1, by omega⟩
    · exact ⟨M2, by omega⟩
  have hsE : hornerSum S (value (2 ^ w) p0) ([p1, p2].map (fun p => (value (2 ^ w) p : Int)))
      = ((T * T * value (2 ^ w) p0 + T * value (2 ^ w) p1 + value (2 ^ w) p2 : Nat) : Int) := by
    simp only [hornerSum, List.map, hTi]; push_cast; grind
  have hsO : hornerSum S (value (2 ^ w) q0) ([q1, q2].map (fun p => (value (2 ^ w) p : Int)))
      = ((T * T * value (2 ^ w) q0 + T * value (2 ^ w) q1 + value (2 ^ w) q2 : Nat) : Int) := by
    simp only [hornerSum, List.map, hTi]; push_cast; grind
  have bigK : 65536 * K ≤ 2 ^ w * K := Nat.mul_le_mul_right _ big
  obtain ⟨ev, el, eL⟩ := horner_right hS' L0 l0 parts (by rw [hsE, hN]; exact_mod_cast (show _ < 2 ^ w * K by omega)) (by rw [hsE]; omega)
  obtain ⟨ov, ol, oL⟩ := horner_right hS' M0 m0 parts' (by rw [hsO, hN]; exact_mod_cast (show _ < 2 ^ w * K by omega)) (by rw [hsO]; omega)
  rw [hsE] at ev
  rw [hsO] at ov
  have ev' : value (2 ^ w) (horner w S k [p0, p1, p2]) = T * T * value (2 ^ w) p0 + T * value (2 ^ w) p1 + value (2 ^ w) p2 := by exact_mod_cast ev
  have ov' : value (2 ^ w) (horner w S k [q0, q1, q2]) = T * T * value (2 ^ w) q0 + T * value (2 ^ w) q1 + value (2 ^ w) q2 := by exact_mod_cast ov
  have fits : 2 * (2 ^ A * (T * T * value (2 ^ w) p0 + T * value (2 ^ w) p1 + value (2 ^ w) p2)
      + 2 ^ B * (T * T * value (2 ^ w) q0 + T * value (2 ^ w) q1 + value (2 ^ w) q2)) < (2 ^ w) ^ (k + 1) := by
    rw [hN]
    have : 2 ^ A * (T * T * value (2 ^ w) p0 + T * value (2 ^ w) p1 + value (2 ^ w) p2) ≤ 2 * (273 * K) :=
      Nat.mul_le_mul pA (by omega)
    have : 2 ^ B * (T * T * value (2 ^ w) q0 + T * value (2 ^ w) q1 + value (2 ^ w) q2) ≤ 4 * (273 * K) :=
      Nat.mul_le_mul pB (by omega)
    omega
  have r := evenOdd_right (w := w) (A := A) (B := B) (k := k) (by omega) (by omega) eL oL el ol ev' ov' fits
  have eE : (2 : Int) ^ (2 * S) * (value (2 ^ w) p0 : Int) + 2 ^ S * value (2 ^ w) p1 + value (2 ^ w) p2
      = ((T * T * value (2 ^ w) p0 + T * value (2 ^ w) p1 + value (2 ^ w) p2 : Nat) : Int) := by
    rw [hT2i, hTi]; push_cast; grind
  have oO : (2 : Int) ^ (2 * S) * (value (2 ^ w) q0 : Int) + 2 ^ S * value (2 ^ w) q1 + value (2 ^ w) q2
      = ((T * T * value (2 ^ w) q0 + T * value (2 ^ w) q1 + value (2 ^ w) q2 : Nat) : Int) := by
    rw [hT2i, hTi]; push_cast; grind
  simp only [E, O, d, eE, oO]
  exact r

/-- **`toom66`'s value at 1/4, times `4^5`,** by `horner` over the six parts. -/
theorem quarterOf_right {w k : Nat} (hw : 16 ≤ w) {p0 p1 p2 p3 p4 p5 : List Nat}
    (L0 : Limbs (2 ^ w) p0) (L1 : Limbs (2 ^ w) p1) (L2 : Limbs (2 ^ w) p2) (L3 : Limbs (2 ^ w) p3) (L4 : Limbs (2 ^ w) p4) (L5 : Limbs (2 ^ w) p5)
    (l0 : p0.length ≤ k) (l1 : p1.length ≤ k) (l2 : p2.length ≤ k) (l3 : p3.length ≤ k) (l4 : p4.length ≤ k) (l5 : p5.length ≤ k) :
    (value (2 ^ w) (horner w 2 k [p0, p1, p2, p3, p4, p5]) : Int) = 1024 * (value (2 ^ w) p0 : Int) + 256 * value (2 ^ w) p1
        + 64 * value (2 ^ w) p2 + 16 * value (2 ^ w) p3 + 4 * value (2 ^ w) p4 + value (2 ^ w) p5
      ∧ (horner w 2 k [p0, p1, p2, p3, p4, p5]).length = k + 1 ∧ Limbs (2 ^ w) (horner w 2 k [p0, p1, p2, p3, p4, p5]) := by
  have K0 := part_lt L0 l0
  have K1 := part_lt L1 l1
  have K2 := part_lt L2 l2
  have K3 := part_lt L3 l3
  have K4 := part_lt L4 l4
  have K5 := part_lt L5 l5
  have hN : (2 ^ w) ^ (k + 1) = 2 ^ w * (2 ^ w) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have big : 65536 ≤ 2 ^ w := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) hw; simpa using this
  generalize (2 ^ w) ^ k = K at *
  have bigK : 65536 * K ≤ 2 ^ w * K := Nat.mul_le_mul_right _ big
  have parts : ∀ x ∈ [p1, p2, p3, p4, p5], Limbs (2 ^ w) x ∧ x.length ≤ k + 1 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨L1, by omega⟩
    · exact ⟨L2, by omega⟩
    · exact ⟨L3, by omega⟩
    · exact ⟨L4, by omega⟩
    · exact ⟨L5, by omega⟩
  have hs : hornerSum 2 (value (2 ^ w) p0) ([p1, p2, p3, p4, p5].map (fun p => (value (2 ^ w) p : Int)))
      = 1024 * (value (2 ^ w) p0 : Int) + 256 * value (2 ^ w) p1 + 64 * value (2 ^ w) p2 + 16 * value (2 ^ w) p3 + 4 * value (2 ^ w) p4
        + value (2 ^ w) p5 := by
    simp only [hornerSum, List.map]; grind
  have fit : 1024 * value (2 ^ w) p0 + 256 * value (2 ^ w) p1 + 64 * value (2 ^ w) p2 + 16 * value (2 ^ w) p3 + 4 * value (2 ^ w) p4
      + value (2 ^ w) p5 < 2 ^ w * K := by omega
  obtain ⟨v, l, L⟩ := horner_right (S := 2) (by omega) L0 l0 parts (by rw [hs, hN]; omega) (by rw [hs]; omega)
  rw [hs] at v
  exact ⟨v, l, L⟩

/-- `toom66`'s values of a number: at 1 and −1, 2 and −2, 4 and −4, 1/2 and −1/2 (times `2^5`), each pair with whether the second is below 0 (and then
its absolute value), and at 1/4 (times `4^5`). -/
structure Values6 where
  one : List Nat
  minusOne : List Nat
  belowOne : Bool
  two : List Nat
  minusTwo : List Nat
  belowTwo : Bool
  four : List Nat
  minusFour : List Nat
  belowFour : Bool
  half : List Nat
  minusHalf : List Nat
  belowHalf : Bool
  quarter : List Nat

/-- `sixths`: the parts of `k` limbs, and the highest one. -/
def sixth (k : Nat) (a : List Nat) (i : Nat) : List Nat := if i < 5 then (a.drop (i * k)).take k else a.drop (5 * k)

def values6 (w k : Nat) (a : List Nat) : Values6 :=
  let p := sixth k a
  let v1 := evenOdd w 0 1 0 (horner w 0 k [p 4, p 2, p 0]) (horner w 0 k [p 5, p 3, p 1])
  let v2 := evenOdd w 0 1 1 (horner w 2 k [p 4, p 2, p 0]) (horner w 2 k [p 5, p 3, p 1])
  let v4 := evenOdd w 0 1 2 (horner w 4 k [p 4, p 2, p 0]) (horner w 4 k [p 5, p 3, p 1])
  let vh := evenOdd w 1 2 0 (horner w 2 k [p 0, p 2, p 4]) (horner w 2 k [p 1, p 3, p 5])
  ⟨v1.1, v1.2.1, v1.2.2, v2.1, v2.2.1, v2.2.2, v4.1, v4.2.1, v4.2.2, vh.1, vh.2.1, vh.2.2, horner w 2 k [p 0, p 1, p 2, p 3, p 4, p 5]⟩

/-- **`toom66`'s values of a number of more than `5k` and at most `6k` limbs.** -/
theorem values6_right {k : Nat} {a : List Nat} (ha : Limbs (2 ^ 64) a) (hk' : a.length ≤ 6 * k) :
    let v := values6 64 k a
    let A0 := (value (2 ^ 64) (sixth k a 0) : Int)
    let A1 := (value (2 ^ 64) (sixth k a 1) : Int)
    let A2 := (value (2 ^ 64) (sixth k a 2) : Int)
    let A3 := (value (2 ^ 64) (sixth k a 3) : Int)
    let A4 := (value (2 ^ 64) (sixth k a 4) : Int)
    let A5 := (value (2 ^ 64) (sixth k a 5) : Int)
    let e1 := A0 + A2 + A4
    let o1 := A1 + A3 + A5
    let e2 := A0 + 4 * A2 + 16 * A4
    let o2 := A1 + 4 * A3 + 16 * A5
    let e4 := A0 + 16 * A2 + 256 * A4
    let o4 := A1 + 16 * A3 + 256 * A5
    let eh := 16 * A0 + 4 * A2 + A4
    let oh := 16 * A1 + 4 * A3 + A5
    (value (2 ^ 64) v.one : Int) = e1 + o1 ∧ (value (2 ^ 64) v.minusOne : Int) = (if e1 - o1 < 0 then -(e1 - o1) else e1 - o1)
      ∧ v.belowOne = decide (e1 - o1 < 0)
      ∧ (value (2 ^ 64) v.two : Int) = e2 + 2 * o2 ∧ (value (2 ^ 64) v.minusTwo : Int) = (if e2 - 2 * o2 < 0 then -(e2 - 2 * o2) else e2 - 2 * o2)
      ∧ v.belowTwo = decide (e2 - 2 * o2 < 0)
      ∧ (value (2 ^ 64) v.four : Int) = e4 + 4 * o4 ∧ (value (2 ^ 64) v.minusFour : Int) = (if e4 - 4 * o4 < 0 then -(e4 - 4 * o4) else e4 - 4 * o4)
      ∧ v.belowFour = decide (e4 - 4 * o4 < 0)
      ∧ (value (2 ^ 64) v.half : Int) = 2 * eh + oh ∧ (value (2 ^ 64) v.minusHalf : Int) = (if 2 * eh - oh < 0 then -(2 * eh - oh) else 2 * eh - oh)
      ∧ v.belowHalf = decide (2 * eh - oh < 0)
      ∧ (value (2 ^ 64) v.quarter : Int) = 1024 * A0 + 256 * A1 + 64 * A2 + 16 * A3 + 4 * A4 + A5
      ∧ v.one.length = k + 1 ∧ v.minusOne.length = k + 1 ∧ v.two.length = k + 1 ∧ v.minusTwo.length = k + 1 ∧ v.four.length = k + 1
      ∧ v.minusFour.length = k + 1 ∧ v.half.length = k + 1 ∧ v.minusHalf.length = k + 1 ∧ v.quarter.length = k + 1
      ∧ Limbs (2 ^ 64) v.one ∧ Limbs (2 ^ 64) v.minusOne ∧ Limbs (2 ^ 64) v.two ∧ Limbs (2 ^ 64) v.minusTwo ∧ Limbs (2 ^ 64) v.four
      ∧ Limbs (2 ^ 64) v.minusFour ∧ Limbs (2 ^ 64) v.half ∧ Limbs (2 ^ 64) v.minusHalf ∧ Limbs (2 ^ 64) v.quarter := by
  intro v A0 A1 A2 A3 A4 A5 e1 o1 e2 o2 e4 o4 eh oh
  have L : ∀ i, Limbs (2 ^ 64) (sixth k a i) := by
    intro i; simp only [sixth]; split
    · exact (ha.drop _).take _
    · exact ha.drop _
  have l : ∀ i, (sixth k a i).length ≤ k := by
    intro i; simp only [sixth]; split
    · simp only [List.length_take]; exact Nat.min_le_left _ _
    · simp; omega
  obtain ⟨a1, m1, b1, al1, ml1, aL1, mL1⟩ := pointOf_right (w := 64) (k := k) (S := 0) (A := 0) (B := 0) (by omega) (by omega) (by omega) (by omega)
    (L 4) (L 2) (L 0) (L 5) (L 3) (L 1) (l 4) (l 2) (l 0) (l 5) (l 3) (l 1)
  obtain ⟨a2, m2, b2, al2, ml2, aL2, mL2⟩ := pointOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (by omega)
    (L 4) (L 2) (L 0) (L 5) (L 3) (L 1) (l 4) (l 2) (l 0) (l 5) (l 3) (l 1)
  obtain ⟨a4, m4, b4, al4, ml4, aL4, mL4⟩ := pointOf_right (w := 64) (k := k) (S := 4) (A := 0) (B := 2) (by omega) (by omega) (by omega) (by omega)
    (L 4) (L 2) (L 0) (L 5) (L 3) (L 1) (l 4) (l 2) (l 0) (l 5) (l 3) (l 1)
  obtain ⟨ah, mh, bh, alh, mlh, aLh, mLh⟩ := pointOf_right (w := 64) (k := k) (S := 2) (A := 1) (B := 0) (by omega) (by omega) (by omega) (by omega)
    (L 0) (L 2) (L 4) (L 1) (L 3) (L 5) (l 0) (l 2) (l 4) (l 1) (l 3) (l 5)
  obtain ⟨aq, lq, Lq⟩ := quarterOf_right (w := 64) (k := k) (by omega) (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) (l 0) (l 1) (l 2) (l 3) (l 4) (l 5)
  simp only [Nat.reduceMul, Nat.reduceAdd, Int.reducePow, Int.pow_zero, Int.one_mul] at a1 m1 b1 a2 m2 b2 a4 m4 b4 ah mh bh
  simp only [v, values6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, aq, al1, ml1, al2, ml2, al4, ml4, alh, mlh, lq, aL1, mL1, aL2, mL2, aL4, mL4, aLh, mLh, Lq⟩
  · rw [a1] <;> simp only [e1, o1, A0, A1, A2, A3, A4, A5] <;> omega
  · rw [m1] <;> simp only [e1, o1, A0, A1, A2, A3, A4, A5] <;> split <;> split <;> omega
  · rw [b1] <;> simp only [e1, o1, A0, A1, A2, A3, A4, A5, decide_eq_decide] <;> omega
  · rw [a2] <;> simp only [e2, o2, A0, A1, A2, A3, A4, A5] <;> omega
  · rw [m2] <;> simp only [e2, o2, A0, A1, A2, A3, A4, A5] <;> split <;> split <;> omega
  · rw [b2] <;> simp only [e2, o2, A0, A1, A2, A3, A4, A5, decide_eq_decide] <;> omega
  · rw [a4] <;> simp only [e4, o4, A0, A1, A2, A3, A4, A5] <;> omega
  · rw [m4] <;> simp only [e4, o4, A0, A1, A2, A3, A4, A5] <;> split <;> split <;> omega
  · rw [b4] <;> simp only [e4, o4, A0, A1, A2, A3, A4, A5, decide_eq_decide] <;> omega
  · rw [ah] <;> simp only [eh, oh, A0, A1, A2, A3, A4, A5] <;> omega
  · rw [mh] <;> simp only [eh, oh, A0, A1, A2, A3, A4, A5] <;> split <;> split <;> omega
  · rw [bh] <;> simp only [eh, oh, A0, A1, A2, A3, A4, A5, decide_eq_decide] <;> omega

/-- `toom66`'s eleven products in `interpolate6`'s order: at 1, −1, 2, −2, 4, −4, 1/2, −1/2, 1/4, and those of the lowest and of the highest sixths;
and whether the values at −1, −2, −4 and −1/2 of the product are below 0 (a square's aren't). -/
def toom6Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (same : Bool) (k : Nat) (a b : List Nat) :
    List (List Nat) × Bool × Bool × Bool × Bool :=
  let x := values6 w k a
  let y := if same then x else values6 w k b
  ([mul same x.one y.one, mul same x.minusOne y.minusOne, mul same x.two y.two, mul same x.minusTwo y.minusTwo, mul same x.four y.four,
    mul same x.minusFour y.minusFour, mul same x.half y.half, mul same x.minusHalf y.minusHalf, mul same x.quarter y.quarter,
    mul same (sixth k a 0) (sixth k b 0), mul same (sixth k a 5) (sixth k b 5)],
    !same && x.belowOne != y.belowOne, !same && x.belowTwo != y.belowTwo, !same && x.belowFour != y.belowFour,
    !same && x.belowHalf != y.belowHalf)

/-- `interpolate6`'s last lines: the products at 0 and ∞ where they are, the even coefficients' lowest `2k` limbs beside them and the rest of each added,
then the odd coefficients added. (`c2`, `c4`, `c6`, `c8` are in 0, 2, 6, 4; `c1`, `c3`, `c5`, `c7`, `c9` in 8, 7, 1, 3, 5.) -/
def recompose6 (w k : Nat) (v : List (List Nat)) : List Nat :=
  let c2 := v.getD 0 []
  let c4 := v.getD 2 []
  let c6 := v.getD 6 []
  let c8 := v.getD 4 []
  let r := v.getD 9 [] ++ c2.take (2 * k) ++ c4.take (2 * k) ++ c6.take (2 * k) ++ c8.take (2 * k) ++ v.getD 10 []
  let r := addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) r (4 * k) (c2.drop (2 * k))) (6 * k) (c4.drop (2 * k))) (8 * k)
    (c6.drop (2 * k))) (10 * k) (c8.drop (2 * k))
  addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) r k (v.getD 8 [])) (3 * k) (v.getD 7 [])) (5 * k) (v.getD 1 []))
    (7 * k) (v.getD 3 [])) (9 * k) (v.getD 5 [])

/-- `toom66`: the products, the steps that find the coefficients from them (`interpolate6`), and the coefficients where they go. -/
def toom6 (w : Nat) : Way := fun mul same a b =>
  let k := (a.length + 5) / 6
  let p := toom6Products w mul same k a b
  let v := exec w p.1 (toom6Steps p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  recompose6 w k (v.take 9 ++ p.1.drop 9)

/-- The coefficients of the product of two numbers' sixths. -/
def coeffs6 (β k : Nat) (a b : List Nat) : List Nat :=
  let A := fun i => value β (sixth k a i)
  let B := fun i => value β (sixth k b i)
  [A 0 * B 0, A 0 * B 1 + A 1 * B 0, A 0 * B 2 + A 1 * B 1 + A 2 * B 0, A 0 * B 3 + A 1 * B 2 + A 2 * B 1 + A 3 * B 0,
    A 0 * B 4 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 + A 4 * B 0, A 0 * B 5 + A 1 * B 4 + A 2 * B 3 + A 3 * B 2 + A 4 * B 1 + A 5 * B 0,
    A 1 * B 5 + A 2 * B 4 + A 3 * B 3 + A 4 * B 2 + A 5 * B 1, A 2 * B 5 + A 3 * B 4 + A 4 * B 3 + A 5 * B 2, A 3 * B 5 + A 4 * B 4 + A 5 * B 3,
    A 4 * B 5 + A 5 * B 4, A 5 * B 5]

/-- The coefficients of the product of two numbers' sixths, as numbers. -/
abbrev cs6 (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) : List Nat :=
  [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0, A0 * B4 + A1 * B3 + A2 * B2 + A3 * B1 + A4 * B0,
    A0 * B5 + A1 * B4 + A2 * B3 + A3 * B2 + A4 * B1 + A5 * B0, A1 * B5 + A2 * B4 + A3 * B3 + A4 * B2 + A5 * B1,
    A2 * B5 + A3 * B4 + A4 * B3 + A5 * B2, A3 * B5 + A4 * B4 + A5 * B3, A4 * B5 + A5 * B4, A5 * B5]

theorem form6_one (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (((A0 : Int) + A2 + A4) + (A1 + A3 + A5)) * (((B0 : Int) + B2 + B4) + (B1 + B3 + B5))
      = Form.eval [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; grind

theorem form6_minusOne (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (((A0 : Int) + A2 + A4) - (A1 + A3 + A5)) * (((B0 : Int) + B2 + B4) - (B1 + B3 + B5))
        = Form.eval [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5)
      ∧ -((((A0 : Int) + A2 + A4) - (A1 + A3 + A5)) * (((B0 : Int) + B2 + B4) - (B1 + B3 + B5)))
        = Form.eval [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form6_two (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (((A0 : Int) + 4 * A2 + 16 * A4) + 2 * (A1 + 4 * A3 + 16 * A5)) * (((B0 : Int) + 4 * B2 + 16 * B4) + 2 * (B1 + 4 * B3 + 16 * B5))
      = Form.eval [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; grind

theorem form6_minusTwo (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (((A0 : Int) + 4 * A2 + 16 * A4) - 2 * (A1 + 4 * A3 + 16 * A5)) * (((B0 : Int) + 4 * B2 + 16 * B4) - 2 * (B1 + 4 * B3 + 16 * B5))
        = Form.eval [1, -2, 4, -8, 16, -32, 64, -128, 256, -512, 1024] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5)
      ∧ -((((A0 : Int) + 4 * A2 + 16 * A4) - 2 * (A1 + 4 * A3 + 16 * A5)) * (((B0 : Int) + 4 * B2 + 16 * B4) - 2 * (B1 + 4 * B3 + 16 * B5)))
        = Form.eval [-1, 2, -4, 8, -16, 32, -64, 128, -256, 512, -1024] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form6_four (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (((A0 : Int) + 16 * A2 + 256 * A4) + 4 * (A1 + 16 * A3 + 256 * A5)) * (((B0 : Int) + 16 * B2 + 256 * B4) + 4 * (B1 + 16 * B3 + 256 * B5))
      = Form.eval [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; grind

theorem form6_minusFour (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (((A0 : Int) + 16 * A2 + 256 * A4) - 4 * (A1 + 16 * A3 + 256 * A5)) * (((B0 : Int) + 16 * B2 + 256 * B4) - 4 * (B1 + 16 * B3 + 256 * B5))
        = Form.eval [1, -4, 16, -64, 256, -1024, 4096, -16384, 65536, -262144, 1048576] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5)
      ∧ -((((A0 : Int) + 16 * A2 + 256 * A4) - 4 * (A1 + 16 * A3 + 256 * A5))
          * (((B0 : Int) + 16 * B2 + 256 * B4) - 4 * (B1 + 16 * B3 + 256 * B5)))
        = Form.eval [-1, 4, -16, 64, -256, 1024, -4096, 16384, -65536, 262144, -1048576] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form6_half (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (2 * (16 * (A0 : Int) + 4 * A2 + A4) + (16 * A1 + 4 * A3 + A5)) * (2 * (16 * (B0 : Int) + 4 * B2 + B4) + (16 * B1 + 4 * B3 + B5))
      = Form.eval [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; grind

theorem form6_minusHalf (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (2 * (16 * (A0 : Int) + 4 * A2 + A4) - (16 * A1 + 4 * A3 + A5)) * (2 * (16 * (B0 : Int) + 4 * B2 + B4) - (16 * B1 + 4 * B3 + B5))
        = Form.eval [1024, -512, 256, -128, 64, -32, 16, -8, 4, -2, 1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5)
      ∧ -((2 * (16 * (A0 : Int) + 4 * A2 + A4) - (16 * A1 + 4 * A3 + A5)) * (2 * (16 * (B0 : Int) + 4 * B2 + B4) - (16 * B1 + 4 * B3 + B5)))
        = Form.eval [-1024, 512, -256, 128, -64, 32, -16, 8, -4, 2, -1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form6_quarter (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    (1024 * (A0 : Int) + 256 * A1 + 64 * A2 + 16 * A3 + 4 * A4 + A5) * (1024 * (B0 : Int) + 256 * B1 + 64 * B2 + 16 * B3 + 4 * B4 + B5)
      = Form.eval [1048576, 262144, 65536, 16384, 4096, 1024, 256, 64, 16, 4, 1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; grind

theorem form6_ends (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5)
      ∧ ((A5 * B5 : Nat) : Int) = Form.eval [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (cs6 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- What's said of eleven numbers, nine working ones and two read, given what's said of each. -/
theorem holds_eleven {w L : Nat} {c : List Nat} {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : List Nat} {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 : Form}
    (h0 : p0.length = L ∧ Limbs (2 ^ w) p0 ∧ f0.length = c.length ∧ (value (2 ^ w) p0 : Int) = f0.eval c)
    (h1 : p1.length = L ∧ Limbs (2 ^ w) p1 ∧ f1.length = c.length ∧ (value (2 ^ w) p1 : Int) = f1.eval c)
    (h2 : p2.length = L ∧ Limbs (2 ^ w) p2 ∧ f2.length = c.length ∧ (value (2 ^ w) p2 : Int) = f2.eval c)
    (h3 : p3.length = L ∧ Limbs (2 ^ w) p3 ∧ f3.length = c.length ∧ (value (2 ^ w) p3 : Int) = f3.eval c)
    (h4 : p4.length = L ∧ Limbs (2 ^ w) p4 ∧ f4.length = c.length ∧ (value (2 ^ w) p4 : Int) = f4.eval c)
    (h5 : p5.length = L ∧ Limbs (2 ^ w) p5 ∧ f5.length = c.length ∧ (value (2 ^ w) p5 : Int) = f5.eval c)
    (h6 : p6.length = L ∧ Limbs (2 ^ w) p6 ∧ f6.length = c.length ∧ (value (2 ^ w) p6 : Int) = f6.eval c)
    (h7 : p7.length = L ∧ Limbs (2 ^ w) p7 ∧ f7.length = c.length ∧ (value (2 ^ w) p7 : Int) = f7.eval c)
    (h8 : p8.length = L ∧ Limbs (2 ^ w) p8 ∧ f8.length = c.length ∧ (value (2 ^ w) p8 : Int) = f8.eval c)
    (h9 : p9.length ≤ L ∧ Limbs (2 ^ w) p9 ∧ f9.length = c.length ∧ (value (2 ^ w) p9 : Int) = f9.eval c)
    (h10 : p10.length ≤ L ∧ Limbs (2 ^ w) p10 ∧ f10.length = c.length ∧ (value (2 ^ w) p10 : Int) = f10.eval c) :
    Holds w 9 L c [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
    · exact h4.2.2.1
    · exact h5.2.2.1
    · exact h6.2.2.1
    · exact h7.2.2.1
    · exact h8.2.2.1
    · exact h9.2.2.1
    · exact h10.2.2.1
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
    · exact h5.2.1
    · exact h6.2.1
    · exact h7.2.1
    · exact h8.2.1
    · exact h9.2.1
    · exact h10.2.1
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0.1, 0, by show (value (2 ^ w) p0 : Int) = f0.eval c + 0 * _; rw [h0.2.2.2]; simp⟩
    · exact ⟨h1.1, 0, by show (value (2 ^ w) p1 : Int) = f1.eval c + 0 * _; rw [h1.2.2.2]; simp⟩
    · exact ⟨h2.1, 0, by show (value (2 ^ w) p2 : Int) = f2.eval c + 0 * _; rw [h2.2.2.2]; simp⟩
    · exact ⟨h3.1, 0, by show (value (2 ^ w) p3 : Int) = f3.eval c + 0 * _; rw [h3.2.2.2]; simp⟩
    · exact ⟨h4.1, 0, by show (value (2 ^ w) p4 : Int) = f4.eval c + 0 * _; rw [h4.2.2.2]; simp⟩
    · exact ⟨h5.1, 0, by show (value (2 ^ w) p5 : Int) = f5.eval c + 0 * _; rw [h5.2.2.2]; simp⟩
    · exact ⟨h6.1, 0, by show (value (2 ^ w) p6 : Int) = f6.eval c + 0 * _; rw [h6.2.2.2]; simp⟩
    · exact ⟨h7.1, 0, by show (value (2 ^ w) p7 : Int) = f7.eval c + 0 * _; rw [h7.2.2.2]; simp⟩
    · exact ⟨h8.1, 0, by show (value (2 ^ w) p8 : Int) = f8.eval c + 0 * _; rw [h8.2.2.2]; simp⟩
  · intro i hi hb
    simp only [List.length_cons, List.length_nil] at hb
    rcases (by omega : i = 9 ∨ i = 10) with rfl | rfl
    · exact ⟨h9.1, h9.2.2.2⟩
    · exact ⟨h10.1, h10.2.2.2⟩

/-- **`toom66`'s products are the values of the forms** that the steps start from, at the coefficients of the product. -/
theorem toom6Products_right {mul : Bool → List Nat → List Nat → List Nat} {same : Bool} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (hs : same = true → a = b) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (bl : b.length ≤ a.length) (k5 : 5 * k < b.length) (k6 : a.length ≤ 6 * k) :
    let P := toom6Products 64 mul same k a b
    Holds 64 9 (2 * k + 2) (coeffs6 (2 ^ 64) k a b) P.1 (toom6Forms P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2)
      ∧ (P.1.getD 9 []).length = 2 * k ∧ (P.1.getD 10 []).length = a.length + b.length - 10 * k := by
  have sL : ∀ {x : List Nat}, Limbs (2 ^ 64) x → ∀ i, Limbs (2 ^ 64) (sixth k x i) := by
    intro x hx i; simp only [sixth]; split
    · exact (hx.drop _).take _
    · exact hx.drop _
  have pa0 : (sixth k a 0).length = k := by simp [sixth]; omega
  have pb0 : (sixth k b 0).length = k := by simp [sixth]; omega
  have pa5 : (sixth k a 5).length = a.length - 5 * k := by simp [sixth]
  have pb5 : (sixth k b 5).length = b.length - 5 * k := by simp [sixth]
  obtain ⟨v9, l9, L9⟩ := hm same (sixth k a 0) (sixth k b 0) (fun h => by rw [hs h]) (sL ha 0) (sL hb 0) (by omega) (by omega)
  obtain ⟨v10, l10, L10⟩ := hm same (sixth k a 5) (sixth k b 5) (fun h => by rw [hs h]) (sL ha 5) (sL hb 5) (by omega) (by omega)
  have l9' : (mul same (sixth k a 0) (sixth k b 0)).length = 2 * k := by rw [l9, pa0, pb0]; omega
  have l10' : (mul same (sixth k a 5) (sixth k b 5)).length ≤ 2 * k + 2 := by rw [l10, pa5, pb5]; omega
  have l10'' : (mul same (sixth k a 5) (sixth k b 5)).length = a.length + b.length - 10 * k := by rw [l10, pa5, pb5]; omega
  have l9'' : (mul same (sixth k a 0) (sixth k b 0)).length ≤ 2 * k + 2 := by rw [l9']; omega
  clear l9 l10 pa0 pb0 pa5 pb5 sL
  have xa := values6_right (k := k) ha k6
  have xb := values6_right (k := k) hb (by omega)
  have exy : same = true → values6 64 k a = values6 64 k b := fun h => by rw [hs h]
  have eab : same = true → value (2 ^ 64) (sixth k a 0) = value (2 ^ 64) (sixth k b 0) ∧ value (2 ^ 64) (sixth k a 1) = value (2 ^ 64) (sixth k b 1)
      ∧ value (2 ^ 64) (sixth k a 2) = value (2 ^ 64) (sixth k b 2) ∧ value (2 ^ 64) (sixth k a 3) = value (2 ^ 64) (sixth k b 3)
      ∧ value (2 ^ 64) (sixth k a 4) = value (2 ^ 64) (sixth k b 4) ∧ value (2 ^ 64) (sixth k a 5) = value (2 ^ 64) (sixth k b 5) :=
    fun h => by rw [hs h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ey : (if same = true then values6 64 k a else values6 64 k b) = values6 64 k b := by
    split
    · rename_i h; rw [hs h]
    · rfl
  simp only [toom6Products, ey, coeffs6]
  generalize values6 64 k a = x at *
  generalize values6 64 k b = y at *
  obtain ⟨x1, xm1, xs1, x2, xm2, xs2, x4, xm4, xs4, xh, xmh, xsh, xq, xl1, xlm1, xl2, xlm2, xl4, xlm4, xlh, xlmh, xlq,
    xL1, xLm1, xL2, xLm2, xL4, xLm4, xLh, xLmh, xLq⟩ := xa
  obtain ⟨y1, ym1, ys1, y2, ym2, ys2, y4, ym4, ys4, yh, ymh, ysh, yq, yl1, ylm1, yl2, ylm2, yl4, ylm4, ylh, ylmh, ylq,
    yL1, yLm1, yL2, yLm2, yL4, yLm4, yLh, yLmh, yLq⟩ := xb
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm same x.one y.one (fun h => by rw [exy h]) xL1 yL1 (Nat.le_of_eq (by rw [xl1, yl1])) (Nat.le_of_eq xl1)
  obtain ⟨v1, l1, L1⟩ := hm same x.minusOne y.minusOne (fun h => by rw [exy h]) xLm1 yLm1 (Nat.le_of_eq (by rw [xlm1, ylm1])) (Nat.le_of_eq xlm1)
  obtain ⟨v2, l2, L2⟩ := hm same x.two y.two (fun h => by rw [exy h]) xL2 yL2 (Nat.le_of_eq (by rw [xl2, yl2])) (Nat.le_of_eq xl2)
  obtain ⟨v3, l3, L3⟩ := hm same x.minusTwo y.minusTwo (fun h => by rw [exy h]) xLm2 yLm2 (Nat.le_of_eq (by rw [xlm2, ylm2])) (Nat.le_of_eq xlm2)
  obtain ⟨v4, l4, L4⟩ := hm same x.four y.four (fun h => by rw [exy h]) xL4 yL4 (Nat.le_of_eq (by rw [xl4, yl4])) (Nat.le_of_eq xl4)
  obtain ⟨v5, l5, L5⟩ := hm same x.minusFour y.minusFour (fun h => by rw [exy h]) xLm4 yLm4 (Nat.le_of_eq (by rw [xlm4, ylm4])) (Nat.le_of_eq xlm4)
  obtain ⟨v6, l6, L6⟩ := hm same x.half y.half (fun h => by rw [exy h]) xLh yLh (Nat.le_of_eq (by rw [xlh, ylh])) (Nat.le_of_eq xlh)
  obtain ⟨v7, l7, L7⟩ := hm same x.minusHalf y.minusHalf (fun h => by rw [exy h]) xLmh yLmh (Nat.le_of_eq (by rw [xlmh, ylmh])) (Nat.le_of_eq xlmh)
  obtain ⟨v8, l8, L8⟩ := hm same x.quarter y.quarter (fun h => by rw [exy h]) xLq yLq (Nat.le_of_eq (by rw [xlq, ylq])) (Nat.le_of_eq xlq)
  rw [xl1, yl1, kk] at l0
  rw [xlm1, ylm1, kk] at l1
  rw [xl2, yl2, kk] at l2
  rw [xlm2, ylm2, kk] at l3
  rw [xl4, yl4, kk] at l4
  rw [xlm4, ylm4, kk] at l5
  rw [xlh, ylh, kk] at l6
  rw [xlmh, ylmh, kk] at l7
  rw [xlq, ylq, kk] at l8
  generalize mul same x.one y.one = q0 at *
  generalize mul same x.minusOne y.minusOne = q1 at *
  generalize mul same x.two y.two = q2 at *
  generalize mul same x.minusTwo y.minusTwo = q3 at *
  generalize mul same x.four y.four = q4 at *
  generalize mul same x.minusFour y.minusFour = q5 at *
  generalize mul same x.half y.half = q6 at *
  generalize mul same x.minusHalf y.minusHalf = q7 at *
  generalize mul same x.quarter y.quarter = q8 at *
  generalize mul same (sixth k a 0) (sixth k b 0) = q9 at *
  generalize mul same (sixth k a 5) (sixth k b 5) = q10 at *
  generalize value (2 ^ 64) (sixth k a 0) = A0 at *
  generalize value (2 ^ 64) (sixth k a 1) = A1 at *
  generalize value (2 ^ 64) (sixth k a 2) = A2 at *
  generalize value (2 ^ 64) (sixth k a 3) = A3 at *
  generalize value (2 ^ 64) (sixth k a 4) = A4 at *
  generalize value (2 ^ 64) (sixth k a 5) = A5 at *
  generalize value (2 ^ 64) (sixth k b 0) = B0 at *
  generalize value (2 ^ 64) (sixth k b 1) = B1 at *
  generalize value (2 ^ 64) (sixth k b 2) = B2 at *
  generalize value (2 ^ 64) (sixth k b 3) = B3 at *
  generalize value (2 ^ 64) (sixth k b 4) = B4 at *
  generalize value (2 ^ 64) (sixth k b 5) = B5 at *
  refine ⟨?_, l9', l10''⟩
  apply holds_eleven
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [x1, y1]; exact form6_one A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5
  · refine ⟨l1, L1, by split <;> rfl, ?_⟩
    rw [v1]; push_cast; rw [xm1, ym1, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xs1, ys1]
      by_cases hc : (decide ((A0 : Int) + A2 + A4 - (A1 + A3 + A5) < 0) != decide ((B0 : Int) + B2 + B4 - (B1 + B3 + B5) < 0)) = true
      · simp only [hc, ite_true]; exact (form6_minusOne A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form6_minusOne A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).1
    · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eab rfl
      subst e0 e1 e2 e3 e4 e5
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form6_minusOne A0 A1 A2 A3 A4 A5 A0 A1 A2 A3 A4 A5).1
  · refine ⟨l2, L2, rfl, ?_⟩
    rw [v2]; push_cast; rw [x2, y2]; exact form6_two A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5
  · refine ⟨l3, L3, by split <;> rfl, ?_⟩
    rw [v3]; push_cast; rw [xm2, ym2, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xs2, ys2]
      by_cases hc : (decide ((A0 : Int) + 4 * A2 + 16 * A4 - 2 * (A1 + 4 * A3 + 16 * A5) < 0)
          != decide ((B0 : Int) + 4 * B2 + 16 * B4 - 2 * (B1 + 4 * B3 + 16 * B5) < 0)) = true
      · simp only [hc, ite_true]; exact (form6_minusTwo A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form6_minusTwo A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).1
    · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eab rfl
      subst e0 e1 e2 e3 e4 e5
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form6_minusTwo A0 A1 A2 A3 A4 A5 A0 A1 A2 A3 A4 A5).1
  · refine ⟨l4, L4, rfl, ?_⟩
    rw [v4]; push_cast; rw [x4, y4]; exact form6_four A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5
  · refine ⟨l5, L5, by split <;> rfl, ?_⟩
    rw [v5]; push_cast; rw [xm4, ym4, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xs4, ys4]
      by_cases hc : (decide ((A0 : Int) + 16 * A2 + 256 * A4 - 4 * (A1 + 16 * A3 + 256 * A5) < 0)
          != decide ((B0 : Int) + 16 * B2 + 256 * B4 - 4 * (B1 + 16 * B3 + 256 * B5) < 0)) = true
      · simp only [hc, ite_true]; exact (form6_minusFour A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form6_minusFour A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).1
    · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eab rfl
      subst e0 e1 e2 e3 e4 e5
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form6_minusFour A0 A1 A2 A3 A4 A5 A0 A1 A2 A3 A4 A5).1
  · refine ⟨l6, L6, rfl, ?_⟩
    rw [v6]; push_cast; rw [xh, yh]; exact form6_half A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5
  · refine ⟨l7, L7, by split <;> rfl, ?_⟩
    rw [v7]; push_cast; rw [xmh, ymh, abs_mul_abs]
    cases same
    · simp only [Bool.not_false, Bool.true_and, xsh, ysh]
      by_cases hc : (decide (2 * (16 * (A0 : Int) + 4 * A2 + A4) - (16 * A1 + 4 * A3 + A5) < 0)
          != decide (2 * (16 * (B0 : Int) + 4 * B2 + B4) - (16 * B1 + 4 * B3 + B5) < 0)) = true
      · simp only [hc, ite_true]; exact (form6_minusHalf A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).2
      · simp only [hc, Bool.false_eq_true, ite_false]; exact (form6_minusHalf A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).1
    · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eab rfl
      subst e0 e1 e2 e3 e4 e5
      simp only [Bool.not_true, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact (form6_minusHalf A0 A1 A2 A3 A4 A5 A0 A1 A2 A3 A4 A5).1
  · refine ⟨l8, L8, rfl, ?_⟩
    rw [v8]; push_cast; rw [xq, yq]; exact form6_quarter A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5
  · refine ⟨l9'', L9, rfl, ?_⟩
    rw [v9]; exact (form6_ends A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).1
  · refine ⟨l10', L10, rfl, ?_⟩
    rw [v10]; exact (form6_ends A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5).2

/-- The sum that `interpolate6`'s last lines make. -/
theorem recompose6_sum {F R1 R2 R3 R4 R5 R6 R7 R8 R U0 U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 T2 T4 T6 T8 D2 D4 D6 D8 K P c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int}
    (rv : R = U9 + K ^ 2 * T2 + K ^ 4 * T4 + K ^ 6 * T6 + K ^ 8 * T8 + K ^ 10 * U10) (a1 : R1 = R + K ^ 4 * D2 + c1 * P)
    (a2 : R2 = R1 + K ^ 6 * D4 + c2 * P) (a3 : R3 = R2 + K ^ 8 * D6 + c3 * P) (a4 : R4 = R3 + K ^ 10 * D8 + c4 * P)
    (a5 : R5 = R4 + K * U8 + c5 * P) (a6 : R6 = R5 + K ^ 3 * U7 + c6 * P) (a7 : R7 = R6 + K ^ 5 * U1 + c7 * P)
    (a8 : R8 = R7 + K ^ 7 * U3 + c8 * P) (a9 : F = R8 + K ^ 9 * U5 + c9 * P)
    (cut2 : U0 = T2 + K ^ 2 * D2) (cut4 : U2 = T4 + K ^ 2 * D4) (cut6 : U6 = T6 + K ^ 2 * D6) (cut8 : U4 = T8 + K ^ 2 * D8) :
    F = U9 + K * U8 + K ^ 2 * U0 + K ^ 3 * U7 + K ^ 4 * U2 + K ^ 5 * U1 + K ^ 6 * U6 + K ^ 7 * U3 + K ^ 8 * U4 + K ^ 9 * U5 + K ^ 10 * U10
      + (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) * P := by
  subst rv a1 a2 a3 a4 a5 a6 a7 a8 a9 cut2 cut4 cut6 cut8; grind

/-- **`interpolate6`'s last lines give the product** from its coefficients, modulo `β^N`. -/
theorem recompose6_right {w k N : Nat} (hw : 0 < w) {v : List (List Nat)} {C0 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 : Nat} (hN : 10 * k ≤ N)
    (e0 : (v.getD 0 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 0 []) ∧ value (2 ^ w) (v.getD 0 []) = C2)
    (e1 : (v.getD 1 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 1 []) ∧ value (2 ^ w) (v.getD 1 []) = C5)
    (e2 : (v.getD 2 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 2 []) ∧ value (2 ^ w) (v.getD 2 []) = C4)
    (e3 : (v.getD 3 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 3 []) ∧ value (2 ^ w) (v.getD 3 []) = C7)
    (e4 : (v.getD 4 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 4 []) ∧ value (2 ^ w) (v.getD 4 []) = C8)
    (e5 : (v.getD 5 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 5 []) ∧ value (2 ^ w) (v.getD 5 []) = C9)
    (e6 : (v.getD 6 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 6 []) ∧ value (2 ^ w) (v.getD 6 []) = C6)
    (e7 : (v.getD 7 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 7 []) ∧ value (2 ^ w) (v.getD 7 []) = C3)
    (e8 : (v.getD 8 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 8 []) ∧ value (2 ^ w) (v.getD 8 []) = C1)
    (e9 : (v.getD 9 []).length = 2 * k ∧ Limbs (2 ^ w) (v.getD 9 []) ∧ value (2 ^ w) (v.getD 9 []) = C0)
    (e10 : (v.getD 10 []).length = N - 10 * k ∧ Limbs (2 ^ w) (v.getD 10 []) ∧ value (2 ^ w) (v.getD 10 []) = C10) :
    (∃ c : Int, (value (2 ^ w) (recompose6 w k v) : Int)
        = C0 + ((2 ^ w) ^ k : Nat) * C1 + ((2 ^ w) ^ k : Nat) ^ 2 * C2 + ((2 ^ w) ^ k : Nat) ^ 3 * C3 + ((2 ^ w) ^ k : Nat) ^ 4 * C4
          + ((2 ^ w) ^ k : Nat) ^ 5 * C5 + ((2 ^ w) ^ k : Nat) ^ 6 * C6 + ((2 ^ w) ^ k : Nat) ^ 7 * C7 + ((2 ^ w) ^ k : Nat) ^ 8 * C8
          + ((2 ^ w) ^ k : Nat) ^ 9 * C9 + ((2 ^ w) ^ k : Nat) ^ 10 * C10 + c * ((2 ^ w) ^ N : Nat))
      ∧ (recompose6 w k v).length = N ∧ Limbs (2 ^ w) (recompose6 w k v) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [recompose6]
  generalize v.getD 0 [] = u0 at *
  generalize v.getD 1 [] = u1 at *
  generalize v.getD 2 [] = u2 at *
  generalize v.getD 3 [] = u3 at *
  generalize v.getD 4 [] = u4 at *
  generalize v.getD 5 [] = u5 at *
  generalize v.getD 6 [] = u6 at *
  generalize v.getD 7 [] = u7 at *
  generalize v.getD 8 [] = u8 at *
  generalize v.getD 9 [] = u9 at *
  generalize v.getD 10 [] = u10 at *
  obtain ⟨l0, L0, v0⟩ := e0
  obtain ⟨l1, L1, v1⟩ := e1
  obtain ⟨l2, L2, v2⟩ := e2
  obtain ⟨l3, L3, v3⟩ := e3
  obtain ⟨l4, L4, v4⟩ := e4
  obtain ⟨l5, L5, v5⟩ := e5
  obtain ⟨l6, L6, v6⟩ := e6
  obtain ⟨l7, L7, v7⟩ := e7
  obtain ⟨l8, L8, v8⟩ := e8
  obtain ⟨l9, L9, v9⟩ := e9
  obtain ⟨l10, L10, v10⟩ := e10
  have t0 : (u0.take (2 * k)).length = 2 * k := by simp; omega
  have t2 : (u2.take (2 * k)).length = 2 * k := by simp; omega
  have t6 : (u6.take (2 * k)).length = 2 * k := by simp; omega
  have t4 : (u4.take (2 * k)).length = 2 * k := by simp; omega
  have cut2 := value_take_drop (β := 2 ^ w) u0 (2 * k)
  have cut4 := value_take_drop (β := 2 ^ w) u2 (2 * k)
  have cut6 := value_take_drop (β := 2 ^ w) u6 (2 * k)
  have cut8 := value_take_drop (β := 2 ^ w) u4 (2 * k)
  rw [t0] at cut2
  rw [t2] at cut4
  rw [t6] at cut6
  rw [t4] at cut8
  have rl : (u9 ++ u0.take (2 * k) ++ u2.take (2 * k) ++ u6.take (2 * k) ++ u4.take (2 * k) ++ u10).length = N := by
    simp only [List.length_append, l9, t0, t2, t6, t4, l10]; omega
  have rL : Limbs (2 ^ w) (u9 ++ u0.take (2 * k) ++ u2.take (2 * k) ++ u6.take (2 * k) ++ u4.take (2 * k) ++ u10) :=
    Limbs.append.2 ⟨Limbs.append.2 ⟨Limbs.append.2 ⟨Limbs.append.2 ⟨Limbs.append.2 ⟨L9, L0.take _⟩, L2.take _⟩, L6.take _⟩, L4.take _⟩, L10⟩
  have rv : value (2 ^ w) (u9 ++ u0.take (2 * k) ++ u2.take (2 * k) ++ u6.take (2 * k) ++ u4.take (2 * k) ++ u10)
      = value (2 ^ w) u9 + (2 ^ w) ^ (2 * k) * value (2 ^ w) (u0.take (2 * k)) + (2 ^ w) ^ (4 * k) * value (2 ^ w) (u2.take (2 * k))
        + (2 ^ w) ^ (6 * k) * value (2 ^ w) (u6.take (2 * k)) + (2 ^ w) ^ (8 * k) * value (2 ^ w) (u4.take (2 * k))
        + (2 ^ w) ^ (10 * k) * value (2 ^ w) u10 := by
    rw [value_append, value_append, value_append, value_append, value_append]
    simp only [List.length_append, l9, t0, t2, t6, t4]
    rw [show 2 * k + 2 * k = 4 * k by omega, show 4 * k + 2 * k = 6 * k by omega, show 6 * k + 2 * k = 8 * k by omega,
      show 8 * k + 2 * k = 10 * k by omega]
  generalize u9 ++ u0.take (2 * k) ++ u2.take (2 * k) ++ u6.take (2 * k) ++ u4.take (2 * k) ++ u10 = r at *
  obtain ⟨⟨c1, a1⟩, al1, aL1⟩ := addAt_mod h1 rL (L0.drop (2 * k)) (by omega : 4 * k ≤ r.length)
  generalize addAt (2 ^ w) r (4 * k) (u0.drop (2 * k)) = r1 at *
  obtain ⟨⟨c2, a2⟩, al2, aL2⟩ := addAt_mod h1 aL1 (L2.drop (2 * k)) (by omega : 6 * k ≤ r1.length)
  generalize addAt (2 ^ w) r1 (6 * k) (u2.drop (2 * k)) = r2 at *
  obtain ⟨⟨c3, a3⟩, al3, aL3⟩ := addAt_mod h1 aL2 (L6.drop (2 * k)) (by omega : 8 * k ≤ r2.length)
  generalize addAt (2 ^ w) r2 (8 * k) (u6.drop (2 * k)) = r3 at *
  obtain ⟨⟨c4, a4⟩, al4, aL4⟩ := addAt_mod h1 aL3 (L4.drop (2 * k)) (by omega : 10 * k ≤ r3.length)
  generalize addAt (2 ^ w) r3 (10 * k) (u4.drop (2 * k)) = r4 at *
  obtain ⟨⟨c5, a5⟩, al5, aL5⟩ := addAt_mod h1 aL4 L8 (by omega : k ≤ r4.length)
  generalize addAt (2 ^ w) r4 k u8 = r5 at *
  obtain ⟨⟨c6, a6⟩, al6, aL6⟩ := addAt_mod h1 aL5 L7 (by omega : 3 * k ≤ r5.length)
  generalize addAt (2 ^ w) r5 (3 * k) u7 = r6 at *
  obtain ⟨⟨c7, a7⟩, al7, aL7⟩ := addAt_mod h1 aL6 L1 (by omega : 5 * k ≤ r6.length)
  generalize addAt (2 ^ w) r6 (5 * k) u1 = r7 at *
  obtain ⟨⟨c8, a8⟩, al8, aL8⟩ := addAt_mod h1 aL7 L3 (by omega : 7 * k ≤ r7.length)
  generalize addAt (2 ^ w) r7 (7 * k) u3 = r8 at *
  obtain ⟨⟨c9, a9⟩, al9, aL9⟩ := addAt_mod h1 aL8 L5 (by omega : 9 * k ≤ r8.length)
  refine ⟨⟨c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9, ?_⟩, by omega, aL9⟩
  rw [al8, al7, al6, al5, al4, al3, al2, al1, rl] at a9
  rw [al7, al6, al5, al4, al3, al2, al1, rl] at a8
  rw [al6, al5, al4, al3, al2, al1, rl] at a7
  rw [al5, al4, al3, al2, al1, rl] at a6
  rw [al4, al3, al2, al1, rl] at a5
  rw [al3, al2, al1, rl] at a4
  rw [al2, al1, rl] at a3
  rw [al1, rl] at a2
  rw [rl] at a1
  have pw : ∀ j, (2 ^ w) ^ (j * k) = ((2 ^ w) ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [pw 2] at cut2 cut4 cut6 cut8 rv
  rw [pw 4] at rv a1
  rw [pw 6] at rv a2
  rw [pw 8] at rv a3
  rw [pw 10] at rv a4
  rw [pw 3] at a6
  rw [pw 5] at a7
  rw [pw 7] at a8
  rw [pw 9] at a9
  generalize (2 ^ w) ^ k = K at *
  generalize (2 ^ w) ^ N = P at *
  have cut2' : (value (2 ^ w) u0 : Int) = value (2 ^ w) (u0.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u0.drop (2 * k)) := by
    exact_mod_cast cut2
  have cut4' : (value (2 ^ w) u2 : Int) = value (2 ^ w) (u2.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u2.drop (2 * k)) := by
    exact_mod_cast cut4
  have cut6' : (value (2 ^ w) u6 : Int) = value (2 ^ w) (u6.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u6.drop (2 * k)) := by
    exact_mod_cast cut6
  have cut8' : (value (2 ^ w) u4 : Int) = value (2 ^ w) (u4.take (2 * k)) + (K : Int) ^ 2 * value (2 ^ w) (u4.drop (2 * k)) := by
    exact_mod_cast cut8
  have rv' : (value (2 ^ w) r : Int) = value (2 ^ w) u9 + (K : Int) ^ 2 * value (2 ^ w) (u0.take (2 * k))
      + (K : Int) ^ 4 * value (2 ^ w) (u2.take (2 * k)) + (K : Int) ^ 6 * value (2 ^ w) (u6.take (2 * k))
      + (K : Int) ^ 8 * value (2 ^ w) (u4.take (2 * k)) + (K : Int) ^ 10 * value (2 ^ w) u10 := by exact_mod_cast rv
  push_cast at a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
  rw [← v0, ← v1, ← v2, ← v3, ← v4, ← v5, ← v6, ← v7, ← v8, ← v9, ← v10]
  rw [recompose6_sum rv' a1 a2 a3 a4 a5 a6 a7 a8 a9 cut2' cut4' cut6' cut8']

/-- Eleven numbers as a list of them. -/
theorem eleven {α : Type} {l : List α} (h : l.length = 11) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], _ => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, rfl⟩

/-- The coefficients of the product of two numbers' sixths are below six times the square of a sixth's `β^k`. -/
theorem coeffs6_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 6 * k) (kb : b.length ≤ 6 * k) :
    ∀ x ∈ coeffs6 (2 ^ 64) k a b, x < 6 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have pl : ∀ {x : List Nat}, Limbs (2 ^ 64) x → x.length ≤ 6 * k → ∀ i, value (2 ^ 64) (sixth k x i) < (2 ^ 64) ^ k := by
    intro x hx kx i
    apply part_lt
    · simp only [sixth]; split
      · exact (hx.drop _).take _
      · exact hx.drop _
    · simp only [sixth]; split
      · simp only [List.length_take]; exact Nat.min_le_left _ _
      · simp; omega
  have a0 := pl ha ka 0; have a1 := pl ha ka 1; have a2 := pl ha ka 2; have a3 := pl ha ka 3; have a4 := pl ha ka 4; have a5 := pl ha ka 5
  have b0 := pl hb kb 0; have b1 := pl hb kb 1; have b2 := pl hb kb 2; have b3 := pl hb kb 3; have b4 := pl hb kb 4; have b5 := pl hb kb 5
  clear pl
  simp only [coeffs6]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (sixth k a 0) = A0 at *
  generalize value (2 ^ 64) (sixth k a 1) = A1 at *
  generalize value (2 ^ 64) (sixth k a 2) = A2 at *
  generalize value (2 ^ 64) (sixth k a 3) = A3 at *
  generalize value (2 ^ 64) (sixth k a 4) = A4 at *
  generalize value (2 ^ 64) (sixth k a 5) = A5 at *
  generalize value (2 ^ 64) (sixth k b 0) = B0 at *
  generalize value (2 ^ 64) (sixth k b 1) = B1 at *
  generalize value (2 ^ 64) (sixth k b 2) = B2 at *
  generalize value (2 ^ 64) (sixth k b 3) = B3 at *
  generalize value (2 ^ 64) (sixth k b 4) = B4 at *
  generalize value (2 ^ 64) (sixth k b 5) = B5 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0
  have := m a0 b3; have := m a1 b2; have := m a2 b1; have := m a3 b0
  have := m a0 b4; have := m a1 b3; have := m a2 b2; have := m a3 b1; have := m a4 b0
  have := m a0 b5; have := m a1 b4; have := m a2 b3; have := m a3 b2; have := m a4 b1; have := m a5 b0
  have := m a1 b5; have := m a2 b4; have := m a3 b3; have := m a4 b2; have := m a5 b1
  have := m a2 b5; have := m a3 b4; have := m a4 b3; have := m a5 b2
  have := m a3 b5; have := m a4 b4; have := m a5 b3
  have := m a4 b5; have := m a5 b4; have := m a5 b5
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Room for Toom-6's exact divisions. -/
theorem room6 (k : Nat) : 6 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) * (2 ^ 128 / 8) ≤ (2 ^ 64) ^ (2 * k + 2) := by
  rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide,
    show (2 : Nat) ^ 128 / 8 = 2 ^ 125 by decide]
  generalize (2 ^ 64) ^ k = K
  have h : 6 * 2 ^ 125 ≤ (2 : Nat) ^ 128 := by decide
  have := Nat.mul_le_mul_left (K * K) h
  rw [Nat.mul_comm 6 (K * K), Nat.mul_assoc]
  exact this

/-- The six parts of a number of Toom-6, as numbers. -/
theorem sixths {β : Nat} {a : List Nat} {k : Nat} (hk : 5 * k ≤ a.length) :
    value β a = value β (sixth k a 0) + β ^ k * value β (sixth k a 1) + β ^ (2 * k) * value β (sixth k a 2) + β ^ (3 * k) * value β (sixth k a 3)
      + β ^ (4 * k) * value β (sixth k a 4) + β ^ (5 * k) * value β (sixth k a 5) := by
  have c : ∀ i, i < 5 → value β (a.drop (i * k)) = value β (sixth k a i) + β ^ k * value β (a.drop ((i + 1) * k)) := by
    intro i hi
    have t := value_take_drop (β := β) (a.drop (i * k)) k
    rw [List.drop_drop, show i * k + k = (i + 1) * k by grind] at t
    have l : ((a.drop (i * k)).take k).length = k := by simp; have : (i + 1) * k ≤ 5 * k := Nat.mul_le_mul_right _ (by omega); grind
    rw [l] at t
    simpa [sixth, hi] using t
  have c0 := c 0 (by omega)
  have c1 := c 1 (by omega)
  have c2 := c 2 (by omega)
  have c3 := c 3 (by omega)
  have c4 := c 4 (by omega)
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add, Nat.one_mul] at c0 c1 c2 c3 c4
  have e5 : sixth k a 5 = a.drop (5 * k) := by simp [sixth]
  rw [e5]
  rw [show (1 + 1) * k = 2 * k by omega] at c1 c2
  rw [show (2 + 1) * k = 3 * k by omega] at c2 c3
  rw [show (3 + 1) * k = 4 * k by omega] at c3 c4
  rw [show (4 + 1) * k = 5 * k by omega] at c4
  have q : ∀ j, β ^ (j * k) = (β ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [c0, c1, c2, c3, c4, q 2, q 3, q 4, q 5]
  generalize β ^ k = K
  grind

/-- The product of two numbers by the coefficients of their sixths' product. -/
theorem coeffs6_sum {β k : Nat} {a b : List Nat} (ka : 5 * k ≤ a.length) (kb : 5 * k ≤ b.length) :
    (coeffs6 β k a b).getD 0 0 + β ^ k * (coeffs6 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs6 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs6 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs6 β k a b).getD 4 0 + (β ^ k) ^ 5 * (coeffs6 β k a b).getD 5 0
      + (β ^ k) ^ 6 * (coeffs6 β k a b).getD 6 0 + (β ^ k) ^ 7 * (coeffs6 β k a b).getD 7 0 + (β ^ k) ^ 8 * (coeffs6 β k a b).getD 8 0
      + (β ^ k) ^ 9 * (coeffs6 β k a b).getD 9 0 + (β ^ k) ^ 10 * (coeffs6 β k a b).getD 10 0 = value β a * value β b := by
  have q : ∀ j, β ^ (j * k) = (β ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [sixths ka, sixths kb, q 2, q 3, q 4, q 5]
  show _ = _
  simp only [coeffs6, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (sixth k a 0) = A0
  generalize value β (sixth k a 1) = A1
  generalize value β (sixth k a 2) = A2
  generalize value β (sixth k a 3) = A3
  generalize value β (sixth k a 4) = A4
  generalize value β (sixth k a 5) = A5
  generalize value β (sixth k b 0) = B0
  generalize value β (sixth k b 1) = B1
  generalize value β (sixth k b 2) = B2
  generalize value β (sixth k b 3) = B3
  generalize value β (sixth k b 4) = B4
  generalize value β (sixth k b 5) = B5
  grind

/-- **`toom66` is the product,** for numbers of which the shorter one has a top sixth. -/
theorem toom6_right : Gives (2 ^ 64) 6 (toom6 64) := by
  intro mul same a b hm hs ha hb bl big
  have e1 : a.length + 6 - 1 = a.length + 5 := by omega
  rw [e1] at hm big
  simp only [show (6 : Nat) - 1 = 5 from rfl] at big
  simp only [toom6]
  generalize hk : (a.length + 5) / 6 = k at hm big ⊢
  have k6 : a.length ≤ 6 * k := by omega
  have bnd := coeffs6_lt (k := k) ha hb k6 (by omega)
  obtain ⟨H, l9, l10⟩ := toom6Products_right hm hs ha hb bl big k6
  have F := exec_right (by decide) (by decide) bnd (room6 k)
    (toom6Steps (toom6Products 64 mul same k a b).2.1 (toom6Products 64 mul same k a b).2.2.1 (toom6Products 64 mul same k a b).2.2.2.1
      (toom6Products 64 mul same k a b).2.2.2.2) H (toom6Steps_right _ _ _ _)
  generalize toom6Products 64 mul same k a b = P at H F l9 l10 ⊢
  generalize exec 64 P.1 (toom6Steps P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hP⟩ := eleven (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, hV⟩ := eleven (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l9 l10 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10].take 9 ++ [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10].drop 9
      = [v0, v1, v2, v3, v4, v5, v6, v7, v8, p9, p10] := rfl
  rw [ev]
  have cap : 6 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room6 k
    have : 1 ≤ (2 : Nat) ^ 128 / 8 := by decide
    have := Nat.mul_le_mul_left (6 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 11) : (coeffs6 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs6 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs6]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 2) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 5) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 4) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o3, ol3, oL3⟩ := F.out (i := 3) (by decide) (below (i := 7) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o4, ol4, oL4⟩ := F.out (i := 4) (by decide) (below (i := 8) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o5, ol5, oL5⟩ := F.out (i := 5) (by decide) (below (i := 9) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o6, ol6, oL6⟩ := F.out (i := 6) (by decide) (below (i := 6) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o7, ol7, oL7⟩ := F.out (i := 7) (by decide) (below (i := 3) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨o8, ol8, oL8⟩ := F.out (i := 8) (by decide) (below (i := 1) (by decide)) (by simp [coeffs6, Form.eval])
  obtain ⟨_, r9⟩ := H.read 9 (by decide) (by simp)
  obtain ⟨_, r10⟩ := H.read 10 (by decide) (by simp)
  have L9 := H.limbs 9 (by simp)
  have L10 := H.limbs 10 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 o3 ol3 oL3 o4 ol4 oL4 o5 ol5 oL5
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o6 ol6 oL6 o7 ol7 oL7 o8 ol8 oL8 r9 r10 L9 L10 l9 l10
  have v9' : value (2 ^ 64) p9 = (coeffs6 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom6Forms P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2).getD 9 []).eval (coeffs6 (2 ^ 64) k a b)
        = (((coeffs6 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom6Forms, coeffs6, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r9; exact_mod_cast r9
  have v10' : value (2 ^ 64) p10 = (coeffs6 (2 ^ 64) k a b).getD 10 0 := by
    have e : ((toom6Forms P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2).getD 10 []).eval (coeffs6 (2 ^ 64) k a b)
        = (((coeffs6 (2 ^ 64) k a b).getD 10 0 : Nat) : Int) := by
      simp only [toom6Forms, coeffs6, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r10; exact_mod_cast r10
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose6_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, v3, v4, v5, v6, v7, v8, p9, p10])
    (by decide) (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨ol3, oL3, o3⟩ ⟨ol4, oL4, o4⟩ ⟨ol5, oL5, o5⟩ ⟨ol6, oL6, o6⟩
    ⟨ol7, oL7, o7⟩ ⟨ol8, oL8, o8⟩ ⟨l9, L9, v9'⟩ ⟨l10, L10, v10'⟩
  have t := coeffs6_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs6 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 5 0 = C5 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 6 0 = C6 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 7 0 = C7 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 8 0 = C8 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 9 0 = C9 at cv t
    generalize (coeffs6 (2 ^ 64) k a b).getD 10 0 = C10 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose6 64 k [v0, v1, v2, v3, v4, v5, v6, v7, v8, p9, p10]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 + K ^ 5 * C5 + K ^ 6 * C6 + K ^ 7 * C7 + K ^ 8 * C8 + K ^ 9 * C9
        + K ^ 10 * C10 : Nat) : Int) = ((VA * VB : Nat) : Int) := by
      rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-4/2: a number in four parts by one in two -/

/-- `toom42`'s values of the shorter number from its halves, `b0` of `k` limbs and `b1`: at 1, with the carry as a limb; at −1 as its absolute value
(`distance`) with a zero limb above it, and whether it's below 0; and at 2, the one at 1 and `b1`. -/
def halves2 (w k : Nat) (b : List Nat) : List Nat × List Nat × Bool × List Nat :=
  let s := sum (2 ^ w) (b.take k) (b.drop k)
  let one := s.1 ++ [s.2.toNat]
  let d := distance (2 ^ w) (b.take k) (b.drop k)
  (one, d.1 ++ [0], d.2, (sum (2 ^ w) one (b.drop k)).1)

/-- **`toom42`'s values of the shorter number.** -/
theorem halves2_right {k : Nat} {b : List Nat} (hb : Limbs (2 ^ 64) b) (hk : k < b.length) (hk' : b.length ≤ 2 * k) :
    let v := halves2 64 k b
    let e := (value (2 ^ 64) (b.take k) : Int) - value (2 ^ 64) (b.drop k)
    (value (2 ^ 64) v.1 : Int) = value (2 ^ 64) (b.take k) + value (2 ^ 64) (b.drop k) ∧ (value (2 ^ 64) v.2.1 : Int) = (if e < 0 then -e else e)
      ∧ v.2.2.1 = decide (e < 0) ∧ (value (2 ^ 64) v.2.2.2 : Int) = value (2 ^ 64) (b.take k) + 2 * value (2 ^ 64) (b.drop k)
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ v.2.2.2.length = k + 1
      ∧ Limbs (2 ^ 64) v.1 ∧ Limbs (2 ^ 64) v.2.1 ∧ Limbs (2 ^ 64) v.2.2.2 := by
  have h1 : 1 < 2 ^ 64 := by decide
  have l0 : (b.take k).length = k := by simp; omega
  have l1 : (b.drop k).length ≤ k := by simp; omega
  have L0 : Limbs (2 ^ 64) (b.take k) := hb.take k
  have L1 : Limbs (2 ^ 64) (b.drop k) := hb.drop k
  have b0 := part_lt L0 (by omega : (b.take k).length ≤ k)
  have b1 := part_lt L1 l1
  have big := room_up (w := 64) (by omega) k
  obtain ⟨ov, ol, oL⟩ := sum_up (by omega) L0 L1 l0 l1
  obtain ⟨dv, ds, dl, dL⟩ := distance_right h1 (by omega) L0 L1
  simp only [halves2]
  generalize (sum (2 ^ 64) (b.take k) (b.drop k)).1 ++ [(sum (2 ^ 64) (b.take k) (b.drop k)).2.toNat] = one at *
  obtain ⟨tv, tl, tL⟩ := sum_right h1 (by omega) oL L1
  rw [ol] at tv tl
  generalize hK : (2 ^ 64) ^ k = K at *
  generalize hN : (2 ^ 64) ^ (k + 1) = N at *
  have two : value (2 ^ 64) (sum (2 ^ 64) one (b.drop k)).1 = value (2 ^ 64) (b.take k) + 2 * value (2 ^ 64) (b.drop k) := by
    have : (sum (2 ^ 64) one (b.drop k)).2.toNat = 0 := by
      apply Decidable.byContradiction; intro c
      have : N * 1 ≤ N * (sum (2 ^ 64) one (b.drop k)).2.toNat := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [this] at tv; omega
  refine ⟨by rw [ov]; push_cast; rfl, ?_, ?_, by rw [two]; push_cast; rfl, ol, by simp [dl, l0], tl, oL,
    Limbs.append.2 ⟨dL, Limbs.cons.2 ⟨by omega, .nil⟩⟩, tL⟩
  · rw [value_append, dl, l0]; simp only [value, Nat.mul_zero, Nat.add_zero]; rw [dv]
    generalize value (2 ^ 64) (b.take k) = B0 at *
    generalize value (2 ^ 64) (b.drop k) = B1 at *
    split <;> split <;> omega
  · rw [ds]
    generalize value (2 ^ 64) (b.take k) = B0 at *
    generalize value (2 ^ 64) (b.drop k) = B1 at *
    simp only [decide_eq_decide]; omega

/-- `toom42`'s five products: at 1, −1 and 2 (`a`'s values by `at_one` and `at_two`, `b`'s by `halves2`), of the lowest parts and of the highest ones (the
longer of these first); and whether the value at −1 of the product is below 0. -/
def toom42Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (k : Nat) (a b : List Nat) : List (List Nat) × Bool :=
  let a0 := a.take k
  let a1 := (a.drop k).take k
  let a2 := (a.drop (2 * k)).take k
  let a3 := a.drop (3 * k)
  let o := atOne w a0 a1 a2 a3
  let y := halves2 w k b
  ([mul false o.1 y.1, mul false o.2.1 y.2.1, mul false (atTwo w k a0 a1 a2 a3) y.2.2.2, mul false a0 (b.take k),
    if (b.drop k).length ≤ a3.length then mul false a3 (b.drop k) else mul false (b.drop k) a3], o.2.2 != y.2.2.1)

/-- `toom42`: the products, Toom-3's steps (`interpolate3`), and the coefficients where they go. -/
def toom42 (w : Nat) : Way := fun mul _ a b =>
  let k := (a.length + 3) / 4
  let p := toom42Products w mul k a b
  let v := exec w p.1 (toom3Steps p.2)
  recompose3 w k (v.take 3 ++ p.1.drop 3)

/-- The coefficients of the product of a number's quarters and another one's halves. -/
def coeffs42 (β k : Nat) (a b : List Nat) : List Nat :=
  let a0 := value β (a.take k)
  let a1 := value β ((a.drop k).take k)
  let a2 := value β ((a.drop (2 * k)).take k)
  let a3 := value β (a.drop (3 * k))
  let b0 := value β (b.take k)
  let b1 := value β (b.drop k)
  [a0 * b0, a0 * b1 + a1 * b0, a1 * b1 + a2 * b0, a2 * b1 + a3 * b0, a3 * b1]

abbrev cs42 (A0 A1 A2 A3 B0 B1 : Nat) : List Nat := [A0 * B0, A0 * B1 + A1 * B0, A1 * B1 + A2 * B0, A2 * B1 + A3 * B0, A3 * B1]

theorem form42_one (A0 A1 A2 A3 B0 B1 : Nat) :
    ((A0 : Int) + A1 + A2 + A3) * ((B0 : Int) + B1) = Form.eval [1, 1, 1, 1, 1] (cs42 A0 A1 A2 A3 B0 B1) := by
  simp only [Form.eval]; push_cast; grind

theorem form42_two (A0 A1 A2 A3 B0 B1 : Nat) :
    ((A0 : Int) + 2 * A1 + 4 * A2 + 8 * A3) * ((B0 : Int) + 2 * B1) = Form.eval [1, 2, 4, 8, 16] (cs42 A0 A1 A2 A3 B0 B1) := by
  simp only [Form.eval]; push_cast; grind

theorem form42_minus (A0 A1 A2 A3 B0 B1 : Nat) :
    ((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1) = Form.eval [1, -1, 1, -1, 1] (cs42 A0 A1 A2 A3 B0 B1)
      ∧ -(((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1)) = Form.eval [-1, 1, -1, 1, -1] (cs42 A0 A1 A2 A3 B0 B1) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form42_ends (A0 A1 A2 A3 B0 B1 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0] (cs42 A0 A1 A2 A3 B0 B1)
      ∧ ((A3 * B1 : Nat) : Int) = Form.eval [0, 0, 0, 0, 1] (cs42 A0 A1 A2 A3 B0 B1) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- **`toom42`'s products are the values of the forms** that Toom-3's steps start from, at the coefficients of the product. -/
theorem toom42Products_right {mul : Bool → List Nat → List Nat → List Nat} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (k3 : 3 * k < a.length) (k4 : a.length ≤ 4 * k) (m1 : k < b.length) (m2 : b.length ≤ 2 * k) :
    let P := toom42Products 64 mul k a b
    Holds 64 3 (2 * k + 2) (coeffs42 (2 ^ 64) k a b) P.1 (toom3Forms P.2)
      ∧ (P.1.getD 3 []).length = 2 * k ∧ (P.1.getD 4 []).length = a.length + b.length - 4 * k := by
  have no : false = true → ∀ x y : List Nat, x = y := fun h => by cases h
  have pa0 : (a.take k).length = k := by simp; omega
  have pb0 : (b.take k).length = k := by simp; omega
  have pa3 : (a.drop (3 * k)).length = a.length - 3 * k := by simp
  have pb1 : (b.drop k).length = b.length - k := by simp
  obtain ⟨v3, l3, L3⟩ := hm false (a.take k) (b.take k) (fun h => no h _ _) (ha.take k) (hb.take k) (by omega) (by omega)
  have c4 : let q := if (b.drop k).length ≤ (a.drop (3 * k)).length then mul false (a.drop (3 * k)) (b.drop k) else mul false (b.drop k) (a.drop (3 * k))
      value (2 ^ 64) q = value (2 ^ 64) (a.drop (3 * k)) * value (2 ^ 64) (b.drop k) ∧ q.length = a.length + b.length - 4 * k ∧ Limbs (2 ^ 64) q := by
    intro q
    simp only [q]
    split
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (ha.drop (3 * k)) (hb.drop k) c (by omega)
      exact ⟨v, by rw [l]; omega, L⟩
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (hb.drop k) (ha.drop (3 * k)) (by omega) (by omega)
      exact ⟨by rw [v, Nat.mul_comm], by rw [l]; omega, L⟩
  have l3' : (mul false (a.take k) (b.take k)).length = 2 * k := by rw [l3, pa0, pb0]; omega
  have l3'' : (mul false (a.take k) (b.take k)).length ≤ 2 * k + 2 := by rw [l3']; omega
  obtain ⟨v4, l4, L4⟩ := c4
  have l4' : (if (b.drop k).length ≤ (a.drop (3 * k)).length then mul false (a.drop (3 * k)) (b.drop k)
      else mul false (b.drop k) (a.drop (3 * k))).length ≤ 2 * k + 2 := by rw [l4]; omega
  have q0 : ((a.drop k).take k).length = k := by simp; omega
  have q2 : ((a.drop (2 * k)).take k).length = k := by simp; omega
  have q3 : (a.drop (3 * k)).length ≤ k := by simp; omega
  clear l3 pa3 pb1
  have xa := atOne_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k) (ha.drop (3 * k)) pa0 q0 (Nat.le_of_eq q2) q3
  have x2 := atTwo_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k) (ha.drop (3 * k)) pa0 q0 q2 q3
  have xb := halves2_right hb m1 m2
  simp only [toom42Products, coeffs42]
  generalize atOne 64 (a.take k) ((a.drop k).take k) ((a.drop (2 * k)).take k) (a.drop (3 * k)) = o at *
  generalize atTwo 64 k (a.take k) ((a.drop k).take k) ((a.drop (2 * k)).take k) (a.drop (3 * k)) = t2 at *
  generalize halves2 64 k b = y at *
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := xa
  obtain ⟨t2v, t2l, t2L⟩ := x2
  obtain ⟨y1, ym, ys, y2, yl1, ylm, yl2, yL1, yLm, yL2⟩ := xb
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm false o.1 y.1 (fun h => no h _ _) oL1 yL1 (Nat.le_of_eq (by rw [ol1, yl1])) (Nat.le_of_eq ol1)
  obtain ⟨vm, lm, Lm⟩ := hm false o.2.1 y.2.1 (fun h => no h _ _) oLm yLm (Nat.le_of_eq (by rw [olm, ylm])) (Nat.le_of_eq olm)
  obtain ⟨v2, l2, L2⟩ := hm false t2 y.2.2.2 (fun h => no h _ _) t2L yL2 (Nat.le_of_eq (by rw [t2l, yl2])) (Nat.le_of_eq t2l)
  rw [ol1, yl1, kk] at l0
  rw [olm, ylm, kk] at lm
  rw [t2l, yl2, kk] at l2
  generalize mul false o.1 y.1 = p0 at *
  generalize mul false o.2.1 y.2.1 = pm at *
  generalize mul false t2 y.2.2.2 = p2 at *
  generalize mul false (a.take k) (b.take k) = p3 at *
  generalize (if (b.drop k).length ≤ (a.drop (3 * k)).length then mul false (a.drop (3 * k)) (b.drop k)
    else mul false (b.drop k) (a.drop (3 * k))) = p4 at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) ((a.drop (2 * k)).take k) = A2 at *
  generalize value (2 ^ 64) (a.drop (3 * k)) = A3 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) (b.drop k) = B1 at *
  refine ⟨?_, l3', l4⟩
  apply holds_five
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [o1, y1]; exact form42_one A0 A1 A2 A3 B0 B1
  · refine ⟨lm, Lm, by split <;> rfl, ?_⟩
    rw [vm]; push_cast; rw [om, ym, abs_mul_abs, os, ys]
    by_cases hc : (decide ((A0 : Int) - A1 + A2 - A3 < 0) != decide ((B0 : Int) - B1 < 0)) = true
    · simp only [hc, ite_true]; exact (form42_minus A0 A1 A2 A3 B0 B1).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form42_minus A0 A1 A2 A3 B0 B1).1
  · refine ⟨l2, L2, rfl, ?_⟩
    rw [v2]; push_cast; rw [t2v, y2]; exact form42_two A0 A1 A2 A3 B0 B1
  · refine ⟨l3'', L3, rfl, ?_⟩
    rw [v3]; exact (form42_ends A0 A1 A2 A3 B0 B1).1
  · refine ⟨l4', L4, rfl, ?_⟩
    rw [v4]; exact (form42_ends A0 A1 A2 A3 B0 B1).2

/-- The coefficients of the product of a number's quarters and another one's halves are below three times the square of `β^k`. -/
theorem coeffs42_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 4 * k) (kb : b.length ≤ 2 * k) :
    ∀ x ∈ coeffs42 (2 ^ 64) k a b, x < 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have a0 := part_lt (k := k) (ha.take k) (by simp only [List.length_take]; omega)
  have a1 := part_lt (k := k) ((ha.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a2 := part_lt (k := k) ((ha.drop (2 * k)).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a3 := part_lt (k := k) (ha.drop (3 * k)) (by simp only [List.length_drop]; omega)
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) (hb.drop k) (by simp only [List.length_drop]; omega)
  simp only [coeffs42]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) ((a.drop (2 * k)).take k) = A2 at *
  generalize value (2 ^ 64) (a.drop (3 * k)) = A3 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) (b.drop k) = B1 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a1 b1; have := m a2 b0; have := m a2 b1; have := m a3 b0
  have := m a3 b1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The product of a number in quarters and one in halves by the coefficients. -/
theorem coeffs42_sum {β k : Nat} {a b : List Nat} (ka : 3 * k ≤ a.length) (kb : k ≤ b.length) :
    (coeffs42 β k a b).getD 0 0 + β ^ k * (coeffs42 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs42 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs42 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs42 β k a b).getD 4 0 = value β a * value β b := by
  have p2 : β ^ (2 * k) = (β ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have p3 : β ^ (3 * k) = (β ^ k) ^ 3 := by rw [show 3 * k = k * 3 by omega, Nat.pow_mul]
  have hb := value_take_drop (β := β) b k
  rw [show (b.take k).length = k by simp; omega] at hb
  rw [quarters ka, hb, p2, p3]
  show _ = _
  simp only [coeffs42, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (a.take k) = A0
  generalize value β ((a.drop k).take k) = A1
  generalize value β ((a.drop (2 * k)).take k) = A2
  generalize value β (a.drop (3 * k)) = A3
  generalize value β (b.take k) = B0
  generalize value β (b.drop k) = B1
  grind

/-- **`toom42` is the product** of a number of more than three quarters `k` and at most four by one of more than one and at most two. -/
theorem toom42_right : Gives42 (2 ^ 64) (toom42 64) := by
  intro mul a b hm ha hb k3 m1 m2
  simp only [toom42]
  generalize hk : (a.length + 3) / 4 = k at hm k3 m1 m2 ⊢
  have k4 : a.length ≤ 4 * k := by omega
  have bnd := coeffs42_lt (k := k) ha hb k4 m2
  obtain ⟨H, l3, l4⟩ := toom42Products_right hm ha hb k3 k4 m1 m2
  have F := exec_right (by decide) (by decide) bnd (room3 k) (toom3Steps (toom42Products 64 mul k a b).2) H (toom3Steps_right _)
  generalize toom42Products 64 mul k a b = P at H F l3 l4 ⊢
  generalize exec 64 P.1 (toom3Steps P.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, hP⟩ := five (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, hV⟩ := five (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l3 l4 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4].take 3 ++ [p0, p1, p2, p3, p4].drop 3 = [v0, v1, v2, p3, p4] := rfl
  rw [ev]
  have cap : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room3 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 5) : (coeffs42 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs42 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs42]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 1) (by decide)) (by simp [coeffs42, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 2) (by decide)) (by simp [coeffs42, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 3) (by decide)) (by simp [coeffs42, Form.eval])
  obtain ⟨_, r3⟩ := H.read 3 (by decide) (by simp)
  obtain ⟨_, r4⟩ := H.read 4 (by decide) (by simp)
  have L3 := H.limbs 3 (by simp)
  have L4 := H.limbs 4 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 r3 r4 L3 L4 l3 l4
  have v3' : value (2 ^ 64) p3 = (coeffs42 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom3Forms P.2).getD 3 []).eval (coeffs42 (2 ^ 64) k a b) = (((coeffs42 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom3Forms, coeffs42, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r3; exact_mod_cast r3
  have v4' : value (2 ^ 64) p4 = (coeffs42 (2 ^ 64) k a b).getD 4 0 := by
    have e : ((toom3Forms P.2).getD 4 []).eval (coeffs42 (2 ^ 64) k a b) = (((coeffs42 (2 ^ 64) k a b).getD 4 0 : Nat) : Int) := by
      simp only [toom3Forms, coeffs42, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r4; exact_mod_cast r4
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose3_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, p3, p4]) (by decide) (by omega)
    ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨l3, L3, v3'⟩ ⟨l4, L4, v4'⟩
  have t := coeffs42_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs42 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs42 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs42 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs42 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs42 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose3 64 k [v0, v1, v2, p3, p4]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 : Nat) : Int) = ((VA * VB : Nat) : Int) := by rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-3/2: a number in three parts by one in two -/

/-- `interpolate32`'s steps on the products at 1 and −1 (numbers 0 and 1) and those at 0 and ∞ (2 and 3), for the sign of the value at −1: `c2` and `c1`
come out in 0 and 1. -/
def toom32Steps (below : Bool) : List Step :=
  [if below then .add 1 0 else .comb 1 0 0 0 .less, .exact 1 1 1, .sub 0 1, .sub 0 2, .sub 1 3]

/-- The values of the product at 1 and −1 (or its negation), and at 0 and ∞, as forms in its coefficients `c0, …, c3`. -/
def toom32Forms (below : Bool) : List Form :=
  [[1, 1, 1, 1], if below then [-1, 1, -1, 1] else [1, -1, 1, -1], [1, 0, 0, 0], [0, 0, 0, 1]]

/-- `interpolate32`'s steps give the coefficients, whatever the sign of the value at −1. -/
theorem toom32Steps_right (below : Bool) :
    run 64 2 (2 ^ 128 / 4) (toom32Forms below) (toom32Steps below) = some [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]] := by
  cases below <;> decide

/-- What's said of four numbers, two working ones and two read, given what's said of each. -/
theorem holds_four {w L : Nat} {c : List Nat} {p0 p1 p2 p3 : List Nat} {f0 f1 f2 f3 : Form}
    (h0 : p0.length = L ∧ Limbs (2 ^ w) p0 ∧ f0.length = c.length ∧ (value (2 ^ w) p0 : Int) = f0.eval c)
    (h1 : p1.length = L ∧ Limbs (2 ^ w) p1 ∧ f1.length = c.length ∧ (value (2 ^ w) p1 : Int) = f1.eval c)
    (h2 : p2.length ≤ L ∧ Limbs (2 ^ w) p2 ∧ f2.length = c.length ∧ (value (2 ^ w) p2 : Int) = f2.eval c)
    (h3 : p3.length ≤ L ∧ Limbs (2 ^ w) p3 ∧ f3.length = c.length ∧ (value (2 ^ w) p3 : Int) = f3.eval c) :
    Holds w 2 L c [p0, p1, p2, p3] [f0, f1, f2, f3] := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨h0.1, 0, by show (value (2 ^ w) p0 : Int) = f0.eval c + 0 * _; rw [h0.2.2.2]; simp⟩
    · exact ⟨h1.1, 0, by show (value (2 ^ w) p1 : Int) = f1.eval c + 0 * _; rw [h1.2.2.2]; simp⟩
  · intro i hi hb
    simp only [List.length_cons, List.length_nil] at hb
    rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl
    · exact ⟨h2.1, h2.2.2.2⟩
    · exact ⟨h3.1, h3.2.2.2⟩

/-- `toom32`'s products: at 1 and −1 (`interpolate32`'s order), and those of the lowest third and half and of the highest; and whether the value at −1 of
the product is below 0. -/
def toom32Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (k : Nat) (a b : List Nat) : List (List Nat) × Bool :=
  let a0 := a.take k
  let a1 := (a.drop k).take k
  let a2 := a.drop (2 * k)
  let o := atOne w a0 a1 a2 []
  let y := halves2 w k b
  ([mul false o.1 y.1, mul false o.2.1 y.2.1, mul false a0 (b.take k),
    if (b.drop k).length ≤ a2.length then mul false a2 (b.drop k) else mul false (b.drop k) a2], o.2.2 != y.2.2.1)

/-- `interpolate32`'s last lines: the products at 0 and ∞ where they go with `k` zeros between them, then `c1` and `c2` added. -/
def recompose32 (w k : Nat) (v : List (List Nat)) : List Nat :=
  let r := v.getD 2 [] ++ List.replicate k 0 ++ v.getD 3 []
  addAt (2 ^ w) (addAt (2 ^ w) r k (v.getD 1 [])) (2 * k) (v.getD 0 [])

/-- `toom32`: the products, the steps that find `c1` and `c2` from them (`interpolate32`), and the coefficients where they go. -/
def toom32 (w : Nat) : Way := fun mul _ a b =>
  let k := (a.length + 2) / 3
  let p := toom32Products w mul k a b
  let v := exec w p.1 (toom32Steps p.2)
  recompose32 w k (v.take 2 ++ p.1.drop 2)

/-- The coefficients of the product of a number's thirds and another one's halves. -/
def coeffs32 (β k : Nat) (a b : List Nat) : List Nat :=
  let a0 := value β (a.take k)
  let a1 := value β ((a.drop k).take k)
  let a2 := value β (a.drop (2 * k))
  let b0 := value β (b.take k)
  let b1 := value β (b.drop k)
  [a0 * b0, a0 * b1 + a1 * b0, a1 * b1 + a2 * b0, a2 * b1]

abbrev cs32 (A0 A1 A2 B0 B1 : Nat) : List Nat := [A0 * B0, A0 * B1 + A1 * B0, A1 * B1 + A2 * B0, A2 * B1]

theorem form32_one (A0 A1 A2 B0 B1 : Nat) :
    ((A0 : Int) + A1 + A2) * ((B0 : Int) + B1) = Form.eval [1, 1, 1, 1] (cs32 A0 A1 A2 B0 B1) := by
  simp only [Form.eval]; push_cast; grind

theorem form32_minus (A0 A1 A2 B0 B1 : Nat) :
    ((A0 : Int) - A1 + A2) * ((B0 : Int) - B1) = Form.eval [1, -1, 1, -1] (cs32 A0 A1 A2 B0 B1)
      ∧ -(((A0 : Int) - A1 + A2) * ((B0 : Int) - B1)) = Form.eval [-1, 1, -1, 1] (cs32 A0 A1 A2 B0 B1) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form32_ends (A0 A1 A2 B0 B1 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0] (cs32 A0 A1 A2 B0 B1)
      ∧ ((A2 * B1 : Nat) : Int) = Form.eval [0, 0, 0, 1] (cs32 A0 A1 A2 B0 B1) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- **`toom32`'s products are the values of the forms** that its steps start from, at the coefficients of the product. -/
theorem toom32Products_right {mul : Bool → List Nat → List Nat → List Nat} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (k2 : 2 * k < a.length) (k3 : a.length ≤ 3 * k) (m1 : k < b.length) (m2 : b.length ≤ 2 * k) :
    let P := toom32Products 64 mul k a b
    Holds 64 2 (2 * k + 2) (coeffs32 (2 ^ 64) k a b) P.1 (toom32Forms P.2)
      ∧ (P.1.getD 2 []).length = 2 * k ∧ (P.1.getD 3 []).length = a.length + b.length - 3 * k := by
  have no : false = true → ∀ x y : List Nat, x = y := fun h => by cases h
  have pa0 : (a.take k).length = k := by simp; omega
  have pb0 : (b.take k).length = k := by simp; omega
  have pa2 : (a.drop (2 * k)).length = a.length - 2 * k := by simp
  have pb1 : (b.drop k).length = b.length - k := by simp
  obtain ⟨v2, l2, L2⟩ := hm false (a.take k) (b.take k) (fun h => no h _ _) (ha.take k) (hb.take k) (by omega) (by omega)
  have c3 : let q := if (b.drop k).length ≤ (a.drop (2 * k)).length then mul false (a.drop (2 * k)) (b.drop k) else mul false (b.drop k) (a.drop (2 * k))
      value (2 ^ 64) q = value (2 ^ 64) (a.drop (2 * k)) * value (2 ^ 64) (b.drop k) ∧ q.length = a.length + b.length - 3 * k ∧ Limbs (2 ^ 64) q := by
    intro q
    simp only [q]
    split
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (ha.drop (2 * k)) (hb.drop k) c (by omega)
      exact ⟨v, by rw [l]; omega, L⟩
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (hb.drop k) (ha.drop (2 * k)) (by omega) (by omega)
      exact ⟨by rw [v, Nat.mul_comm], by rw [l]; omega, L⟩
  have l2' : (mul false (a.take k) (b.take k)).length = 2 * k := by rw [l2, pa0, pb0]; omega
  have l2'' : (mul false (a.take k) (b.take k)).length ≤ 2 * k + 2 := by rw [l2']; omega
  obtain ⟨v3, l3, L3⟩ := c3
  have l3' : (if (b.drop k).length ≤ (a.drop (2 * k)).length then mul false (a.drop (2 * k)) (b.drop k)
      else mul false (b.drop k) (a.drop (2 * k))).length ≤ 2 * k + 2 := by rw [l3]; omega
  have q1 : ((a.drop k).take k).length = k := by simp; omega
  have q2 : (a.drop (2 * k)).length ≤ k := by simp; omega
  clear l2 pa2 pb1
  have xa := atOne_right (w := 64) (k := k) (by omega) (ha.take k) ((ha.drop k).take k) (ha.drop (2 * k)) (Limbs.nil) pa0 q1 q2 (by simp)
  have xb := halves2_right hb m1 m2
  simp only [toom32Products, coeffs32]
  generalize atOne 64 (a.take k) ((a.drop k).take k) (a.drop (2 * k)) [] = o at *
  generalize halves2 64 k b = y at *
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := xa
  obtain ⟨y1, ym, ys, _, yl1, ylm, _, yL1, yLm, _⟩ := xb
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm false o.1 y.1 (fun h => no h _ _) oL1 yL1 (Nat.le_of_eq (by rw [ol1, yl1])) (Nat.le_of_eq ol1)
  obtain ⟨vm, lm, Lm⟩ := hm false o.2.1 y.2.1 (fun h => no h _ _) oLm yLm (Nat.le_of_eq (by rw [olm, ylm])) (Nat.le_of_eq olm)
  rw [ol1, yl1, kk] at l0
  rw [olm, ylm, kk] at lm
  generalize mul false o.1 y.1 = p0 at *
  generalize mul false o.2.1 y.2.1 = pm at *
  generalize mul false (a.take k) (b.take k) = p2 at *
  generalize (if (b.drop k).length ≤ (a.drop (2 * k)).length then mul false (a.drop (2 * k)) (b.drop k)
    else mul false (b.drop k) (a.drop (2 * k))) = p3 at *
  simp only [value] at o1 om os
  push_cast at o1 om os
  simp only [Int.add_zero, Int.sub_zero] at o1 om os
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) (a.drop (2 * k)) = A2 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) (b.drop k) = B1 at *
  refine ⟨?_, l2', l3⟩
  apply holds_four
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [o1, y1]; exact form32_one A0 A1 A2 B0 B1
  · refine ⟨lm, Lm, by split <;> rfl, ?_⟩
    rw [vm]; push_cast; rw [om, ym, abs_mul_abs, os, ys]
    by_cases hc : (decide ((A0 : Int) - A1 + A2 < 0) != decide ((B0 : Int) - B1 < 0)) = true
    · simp only [hc, ite_true]; exact (form32_minus A0 A1 A2 B0 B1).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form32_minus A0 A1 A2 B0 B1).1
  · refine ⟨l2'', L2, rfl, ?_⟩
    rw [v2]; exact (form32_ends A0 A1 A2 B0 B1).1
  · refine ⟨l3', L3, rfl, ?_⟩
    rw [v3]; exact (form32_ends A0 A1 A2 B0 B1).2

/-- **`interpolate32`'s last lines give the product** from its coefficients, modulo `β^N`. -/
theorem recompose32_right {w k N : Nat} (hw : 0 < w) {v : List (List Nat)} {C0 C1 C2 C3 : Nat} (hN : 3 * k ≤ N)
    (e0 : (v.getD 0 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 0 []) ∧ value (2 ^ w) (v.getD 0 []) = C2)
    (e1 : (v.getD 1 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 1 []) ∧ value (2 ^ w) (v.getD 1 []) = C1)
    (e2 : (v.getD 2 []).length = 2 * k ∧ Limbs (2 ^ w) (v.getD 2 []) ∧ value (2 ^ w) (v.getD 2 []) = C0)
    (e3 : (v.getD 3 []).length = N - 3 * k ∧ Limbs (2 ^ w) (v.getD 3 []) ∧ value (2 ^ w) (v.getD 3 []) = C3) :
    (∃ c : Int, (value (2 ^ w) (recompose32 w k v) : Int)
        = C0 + ((2 ^ w) ^ k : Nat) * C1 + ((2 ^ w) ^ k : Nat) ^ 2 * C2 + ((2 ^ w) ^ k : Nat) ^ 3 * C3 + c * ((2 ^ w) ^ N : Nat))
      ∧ (recompose32 w k v).length = N ∧ Limbs (2 ^ w) (recompose32 w k v) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [recompose32]
  generalize v.getD 0 [] = u0 at *
  generalize v.getD 1 [] = u1 at *
  generalize v.getD 2 [] = u2 at *
  generalize v.getD 3 [] = u3 at *
  obtain ⟨l0, L0, v0⟩ := e0
  obtain ⟨l1, L1, v1⟩ := e1
  obtain ⟨l2, L2, v2⟩ := e2
  obtain ⟨l3, L3, v3⟩ := e3
  have rl : (u2 ++ List.replicate k 0 ++ u3).length = N := by simp only [List.length_append, List.length_replicate, l2, l3]; omega
  have rL : Limbs (2 ^ w) (u2 ++ List.replicate k 0 ++ u3) := Limbs.append.2 ⟨Limbs.append.2 ⟨L2, Limbs.zeros (by omega) _⟩, L3⟩
  have rv : value (2 ^ w) (u2 ++ List.replicate k 0 ++ u3) = value (2 ^ w) u2 + (2 ^ w) ^ (3 * k) * value (2 ^ w) u3 := by
    rw [value_append, value_append, value_zeros]
    simp only [List.length_append, List.length_replicate, l2]
    rw [show 2 * k + k = 3 * k by omega]; omega
  generalize u2 ++ List.replicate k 0 ++ u3 = r at *
  obtain ⟨⟨c1, a1⟩, al1, aL1⟩ := addAt_mod h1 rL L1 (by omega : k ≤ r.length)
  generalize addAt (2 ^ w) r k u1 = r1 at *
  obtain ⟨⟨c2, a2⟩, al2, aL2⟩ := addAt_mod h1 aL1 L0 (by omega : 2 * k ≤ r1.length)
  refine ⟨⟨c1 + c2, ?_⟩, by omega, aL2⟩
  rw [al1, rl] at a2
  rw [rl] at a1
  have p2 : (2 ^ w) ^ (2 * k) = ((2 ^ w) ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have p3 : (2 ^ w) ^ (3 * k) = ((2 ^ w) ^ k) ^ 3 := by rw [show 3 * k = k * 3 by omega, Nat.pow_mul]
  rw [p3] at rv
  rw [p2] at a2
  generalize (2 ^ w) ^ k = K at *
  generalize (2 ^ w) ^ N = P at *
  have rv' : (value (2 ^ w) r : Int) = value (2 ^ w) u2 + (K : Int) ^ 3 * value (2 ^ w) u3 := by exact_mod_cast rv
  push_cast at a1 a2 ⊢
  rw [← v0, ← v1, ← v2, ← v3, a2, a1, rv']
  grind

/-- Four numbers as a list of them. -/
theorem fourOf {α : Type} {l : List α} (h : l.length = 4) : ∃ x0 x1 x2 x3, l = [x0, x1, x2, x3] := by
  match l, h with
  | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩

/-- The coefficients of the product of a number's thirds and another one's halves are below twice the square of `β^k`. -/
theorem coeffs32_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 3 * k) (kb : b.length ≤ 2 * k) :
    ∀ x ∈ coeffs32 (2 ^ 64) k a b, x < 2 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have a0 := part_lt (k := k) (ha.take k) (by simp only [List.length_take]; omega)
  have a1 := part_lt (k := k) ((ha.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a2 := part_lt (k := k) (ha.drop (2 * k)) (by simp only [List.length_drop]; omega)
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) (hb.drop k) (by simp only [List.length_drop]; omega)
  simp only [coeffs32]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) (a.drop (2 * k)) = A2 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) (b.drop k) = B1 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a1 b1; have := m a2 b0; have := m a2 b1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega

/-- Room for Toom-3/2's exact division. -/
theorem room32 (k : Nat) : 2 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) * (2 ^ 128 / 4) ≤ (2 ^ 64) ^ (2 * k + 2) := by
  rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide,
    show (2 : Nat) ^ 128 / 4 = 2 ^ 126 by decide]
  generalize (2 ^ 64) ^ k = K
  have h : 2 * 2 ^ 126 ≤ (2 : Nat) ^ 128 := by decide
  have := Nat.mul_le_mul_left (K * K) h
  rw [Nat.mul_comm 2 (K * K), Nat.mul_assoc]
  exact this

/-- The product of a number in thirds and one in halves by the coefficients. -/
theorem coeffs32_sum {β k : Nat} {a b : List Nat} (ka : 2 * k ≤ a.length) (kb : k ≤ b.length) :
    (coeffs32 β k a b).getD 0 0 + β ^ k * (coeffs32 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs32 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs32 β k a b).getD 3 0 = value β a * value β b := by
  have p2 : β ^ (2 * k) = (β ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have hb := value_take_drop (β := β) b k
  rw [show (b.take k).length = k by simp; omega] at hb
  rw [thirds ka, hb, p2]
  show _ = _
  simp only [coeffs32, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (a.take k) = A0
  generalize value β ((a.drop k).take k) = A1
  generalize value β (a.drop (2 * k)) = A2
  generalize value β (b.take k) = B0
  generalize value β (b.drop k) = B1
  grind

/-- **`toom32` is the product,** for a number of more than two thirds `k` and at most three, and one of more than `k` limbs and at most `2k`. -/
theorem toom32_right : Gives32 (2 ^ 64) (toom32 64) := by
  intro mul a b hm ha hb big m1 m2
  simp only [toom32]
  generalize hk : (a.length + 2) / 3 = k at hm big m1 m2 ⊢
  have k3 : a.length ≤ 3 * k := by omega
  have bnd := coeffs32_lt (k := k) ha hb k3 m2
  obtain ⟨H, l2, l3⟩ := toom32Products_right hm ha hb big k3 m1 m2
  have F := exec_right (by decide) (by decide) bnd (room32 k) (toom32Steps (toom32Products 64 mul k a b).2) H (toom32Steps_right _)
  generalize toom32Products 64 mul k a b = P at H F l2 l3 ⊢
  generalize exec 64 P.1 (toom32Steps P.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, hP⟩ := fourOf (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, hV⟩ := fourOf (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l2 l3 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3].take 2 ++ [p0, p1, p2, p3].drop 2 = [v0, v1, p2, p3] := rfl
  rw [ev]
  have cap : 2 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room32 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (2 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 4) : (coeffs32 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs32 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs32]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 2) (by decide)) (by simp [coeffs32, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 1) (by decide)) (by simp [coeffs32, Form.eval])
  obtain ⟨_, r2⟩ := H.read 2 (by decide) (by simp)
  obtain ⟨_, r3⟩ := H.read 3 (by decide) (by simp)
  have L2 := H.limbs 2 (by simp)
  have L3 := H.limbs 3 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 r2 r3 L2 L3 l2 l3
  have v2' : value (2 ^ 64) p2 = (coeffs32 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom32Forms P.2).getD 2 []).eval (coeffs32 (2 ^ 64) k a b) = (((coeffs32 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom32Forms, coeffs32, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r2; exact_mod_cast r2
  have v3' : value (2 ^ 64) p3 = (coeffs32 (2 ^ 64) k a b).getD 3 0 := by
    have e : ((toom32Forms P.2).getD 3 []).eval (coeffs32 (2 ^ 64) k a b) = (((coeffs32 (2 ^ 64) k a b).getD 3 0 : Nat) : Int) := by
      simp only [toom32Forms, coeffs32, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r3; exact_mod_cast r3
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose32_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, p2, p3]) (by decide)
    (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨l2, L2, v2'⟩ ⟨l3, L3, v3'⟩
  have t := coeffs32_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs32 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs32 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs32 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs32 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose32 64 k [v0, v1, p2, p3]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 : Nat) : Int) = ((VA * VB : Nat) : Int) := by rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-4/3: a number in four parts by one in three -/

/-- A pair of values from even and odd parts read from the top by `horner` with `2^S`, as `evenOdd` makes them, where the sum fits: the general case of
`pointOf_right`. -/
theorem evenOddOf_right {w k S A B : Nat} (hS : S < w) (hA : A + 1 < w) (hB : B < w) {p : List Nat} {ps : List (List Nat)}
    {q : List Nat} {qs : List (List Nat)} (Lp : Limbs (2 ^ w) p) (lp : p.length ≤ k) (Lq : Limbs (2 ^ w) q) (lq : q.length ≤ k)
    (hps : ∀ x ∈ ps, Limbs (2 ^ w) x ∧ x.length ≤ k + 1) (hqs : ∀ x ∈ qs, Limbs (2 ^ w) x ∧ x.length ≤ k + 1) {E O : Nat}
    (hE : hornerSum S (value (2 ^ w) p) (ps.map (fun x => (value (2 ^ w) x : Int))) = (E : Int))
    (hO : hornerSum S (value (2 ^ w) q) (qs.map (fun x => (value (2 ^ w) x : Int))) = (O : Int))
    (fits : 2 * (2 ^ A * E + 2 ^ B * O) < (2 ^ w) ^ (k + 1)) :
    let v := evenOdd w A (A + 1) B (horner w S k (p :: ps)) (horner w S k (q :: qs))
    let d := 2 ^ A * (E : Int) - 2 ^ B * O
    (value (2 ^ w) v.1 : Int) = 2 ^ A * (E : Int) + 2 ^ B * O ∧ (value (2 ^ w) v.2.1 : Int) = (if d < 0 then -d else d) ∧ v.2.2 = decide (d < 0)
      ∧ v.1.length = k + 1 ∧ v.2.1.length = k + 1 ∧ Limbs (2 ^ w) v.1 ∧ Limbs (2 ^ w) v.2.1 := by
  have pA : E ≤ 2 ^ A * E := Nat.le_mul_of_pos_left E (Nat.two_pow_pos A)
  have pB : O ≤ 2 ^ B * O := Nat.le_mul_of_pos_left O (Nat.two_pow_pos B)
  obtain ⟨ev, el, eL⟩ := horner_right hS Lp lp hps (by rw [hE]; exact_mod_cast (show E < (2 ^ w) ^ (k + 1) by omega)) (by rw [hE]; omega)
  obtain ⟨ov, ol, oL⟩ := horner_right hS Lq lq hqs (by rw [hO]; exact_mod_cast (show O < (2 ^ w) ^ (k + 1) by omega)) (by rw [hO]; omega)
  rw [hE] at ev
  rw [hO] at ov
  exact evenOdd_right hA hB eL oL el ol (by exact_mod_cast ev) (by exact_mod_cast ov) fits

/-- `interpolate43`'s steps on the products at 2, −2, 1 and −1 (numbers 0 to 3) and those at 0 and ∞ (4 and 5), for the signs of the values at −2 and
−1: `c4`, `c3`, `c2`, `c1` come out in 0 to 3. -/
def toom43Steps (below2 below1 : Bool) : List Step :=
  [if below2 then .add 1 0 else .comb 1 0 0 0 .less, if below1 then .add 3 2 else .comb 3 2 0 0 .less, .sub 0 4, .exact 1 1 1, .sub 0 1,
    .sub 2 4, .exact 3 1 1, .comb 1 3 0 1 .minus, .exact 1 1 3, .sub 2 3, .comb 1 5 0 2 .minus, .comb 0 2 0 2 .minus, .exact 0 2 3, .sub 3 1,
    .sub 1 5, .sub 2 0]

/-- The values of the product at 2, −2 (or its negation), 1 and −1 (or its negation), and at 0 and ∞, as forms in its coefficients `c0, …, c5`. -/
def toom43Forms (below2 below1 : Bool) : List Form :=
  [[1, 2, 4, 8, 16, 32], if below2 then [-1, 2, -4, 8, -16, 32] else [1, -2, 4, -8, 16, -32], [1, 1, 1, 1, 1, 1],
    if below1 then [-1, 1, -1, 1, -1, 1] else [1, -1, 1, -1, 1, -1], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]]

/-- `interpolate43`'s steps give the coefficients, whatever the signs of the values at −2 and −1. -/
theorem toom43Steps_right (below2 below1 : Bool) :
    run 64 4 (2 ^ 128 / 4) (toom43Forms below2 below1) (toom43Steps below2 below1)
      = some [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]] := by
  cases below2 <;> cases below1 <;> decide

/-- What's said of six numbers, four working ones and two read, given what's said of each. -/
theorem holds_six {w L : Nat} {c : List Nat} {p0 p1 p2 p3 p4 p5 : List Nat} {f0 f1 f2 f3 f4 f5 : Form}
    (h0 : p0.length = L ∧ Limbs (2 ^ w) p0 ∧ f0.length = c.length ∧ (value (2 ^ w) p0 : Int) = f0.eval c)
    (h1 : p1.length = L ∧ Limbs (2 ^ w) p1 ∧ f1.length = c.length ∧ (value (2 ^ w) p1 : Int) = f1.eval c)
    (h2 : p2.length = L ∧ Limbs (2 ^ w) p2 ∧ f2.length = c.length ∧ (value (2 ^ w) p2 : Int) = f2.eval c)
    (h3 : p3.length = L ∧ Limbs (2 ^ w) p3 ∧ f3.length = c.length ∧ (value (2 ^ w) p3 : Int) = f3.eval c)
    (h4 : p4.length ≤ L ∧ Limbs (2 ^ w) p4 ∧ f4.length = c.length ∧ (value (2 ^ w) p4 : Int) = f4.eval c)
    (h5 : p5.length ≤ L ∧ Limbs (2 ^ w) p5 ∧ f5.length = c.length ∧ (value (2 ^ w) p5 : Int) = f5.eval c) :
    Holds w 4 L c [p0, p1, p2, p3, p4, p5] [f0, f1, f2, f3, f4, f5] := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
    · exact h4.2.2.1
    · exact h5.2.2.1
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
    · exact h5.2.1
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact ⟨h0.1, 0, by show (value (2 ^ w) p0 : Int) = f0.eval c + 0 * _; rw [h0.2.2.2]; simp⟩
    · exact ⟨h1.1, 0, by show (value (2 ^ w) p1 : Int) = f1.eval c + 0 * _; rw [h1.2.2.2]; simp⟩
    · exact ⟨h2.1, 0, by show (value (2 ^ w) p2 : Int) = f2.eval c + 0 * _; rw [h2.2.2.2]; simp⟩
    · exact ⟨h3.1, 0, by show (value (2 ^ w) p3 : Int) = f3.eval c + 0 * _; rw [h3.2.2.2]; simp⟩
  · intro i hi hb
    simp only [List.length_cons, List.length_nil] at hb
    rcases (by omega : i = 4 ∨ i = 5) with rfl | rfl
    · exact ⟨h4.1, h4.2.2.2⟩
    · exact ⟨h5.1, h5.2.2.2⟩

/-- `toom43`'s products: at 2, −2, 1 and −1 (`interpolate43`'s order), and those of the lowest parts and of the highest; and whether the values at −2 and
−1 of the product are below 0. -/
def toom43Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (k : Nat) (a b : List Nat) : List (List Nat) × Bool × Bool :=
  let a0 := a.take k
  let a1 := (a.drop k).take k
  let a2 := (a.drop (2 * k)).take k
  let a3 := a.drop (3 * k)
  let b0 := b.take k
  let b1 := (b.drop k).take k
  let b2 := b.drop (2 * k)
  let o := atOne w a0 a1 a2 a3
  let ob := atOne w b0 b1 b2 []
  let t := evenOdd w 0 1 1 (horner w 2 k [a2, a0]) (horner w 2 k [a3, a1])
  let tb := evenOdd w 0 1 1 (horner w 2 k [b2, b0]) (horner w 2 k [b1])
  ([mul false t.1 tb.1, mul false t.2.1 tb.2.1, mul false o.1 ob.1, mul false o.2.1 ob.2.1, mul false a0 b0,
    if b2.length ≤ a3.length then mul false a3 b2 else mul false b2 a3], t.2.2 != tb.2.2, o.2.2 != ob.2.2)

/-- `interpolate43`'s last lines: the products at 0 and ∞ where they go with `3k` zeros between them, then `c1` to `c4` added. -/
def recompose43 (w k : Nat) (v : List (List Nat)) : List Nat :=
  let r := v.getD 4 [] ++ List.replicate (3 * k) 0 ++ v.getD 5 []
  addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) r k (v.getD 3 [])) (2 * k) (v.getD 2 [])) (3 * k) (v.getD 1 [])) (4 * k)
    (v.getD 0 [])

/-- `toom43`: the products, the steps that find `c1` to `c4` from them (`interpolate43`), and the coefficients where they go. -/
def toom43 (w : Nat) : Way := fun mul _ a b =>
  let k := (a.length + 3) / 4
  let p := toom43Products w mul k a b
  let v := exec w p.1 (toom43Steps p.2.1 p.2.2)
  recompose43 w k (v.take 4 ++ p.1.drop 4)

/-- The coefficients of the product of a number's quarters and another one's thirds. -/
def coeffs43 (β k : Nat) (a b : List Nat) : List Nat :=
  let a0 := value β (a.take k)
  let a1 := value β ((a.drop k).take k)
  let a2 := value β ((a.drop (2 * k)).take k)
  let a3 := value β (a.drop (3 * k))
  let b0 := value β (b.take k)
  let b1 := value β ((b.drop k).take k)
  let b2 := value β (b.drop (2 * k))
  [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0, a1 * b2 + a2 * b1 + a3 * b0, a2 * b2 + a3 * b1, a3 * b2]

abbrev cs43 (A0 A1 A2 A3 B0 B1 B2 : Nat) : List Nat :=
  [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A1 * B2 + A2 * B1 + A3 * B0, A2 * B2 + A3 * B1, A3 * B2]

theorem form43_two (A0 A1 A2 A3 B0 B1 B2 : Nat) :
    ((4 * (A2 : Int) + A0) + 2 * (4 * A3 + A1)) * ((4 * (B2 : Int) + B0) + 2 * B1) = Form.eval [1, 2, 4, 8, 16, 32] (cs43 A0 A1 A2 A3 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form43_minusTwo (A0 A1 A2 A3 B0 B1 B2 : Nat) :
    ((4 * (A2 : Int) + A0) - 2 * (4 * A3 + A1)) * ((4 * (B2 : Int) + B0) - 2 * B1) = Form.eval [1, -2, 4, -8, 16, -32] (cs43 A0 A1 A2 A3 B0 B1 B2)
      ∧ -(((4 * (A2 : Int) + A0) - 2 * (4 * A3 + A1)) * ((4 * (B2 : Int) + B0) - 2 * B1))
        = Form.eval [-1, 2, -4, 8, -16, 32] (cs43 A0 A1 A2 A3 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form43_one (A0 A1 A2 A3 B0 B1 B2 : Nat) :
    ((A0 : Int) + A1 + A2 + A3) * ((B0 : Int) + B1 + B2) = Form.eval [1, 1, 1, 1, 1, 1] (cs43 A0 A1 A2 A3 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form43_minusOne (A0 A1 A2 A3 B0 B1 B2 : Nat) :
    ((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1 + B2) = Form.eval [1, -1, 1, -1, 1, -1] (cs43 A0 A1 A2 A3 B0 B1 B2)
      ∧ -(((A0 : Int) - A1 + A2 - A3) * ((B0 : Int) - B1 + B2)) = Form.eval [-1, 1, -1, 1, -1, 1] (cs43 A0 A1 A2 A3 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form43_ends (A0 A1 A2 A3 B0 B1 B2 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0, 0] (cs43 A0 A1 A2 A3 B0 B1 B2)
      ∧ ((A3 * B2 : Nat) : Int) = Form.eval [0, 0, 0, 0, 0, 1] (cs43 A0 A1 A2 A3 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- **`toom43`'s products are the values of the forms** that its steps start from, at the coefficients of the product. -/
theorem toom43Products_right {mul : Bool → List Nat → List Nat → List Nat} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (k3 : 3 * k < a.length) (k4 : a.length ≤ 4 * k) (m2 : 2 * k < b.length) (m3 : b.length ≤ 3 * k) :
    let P := toom43Products 64 mul k a b
    Holds 64 4 (2 * k + 2) (coeffs43 (2 ^ 64) k a b) P.1 (toom43Forms P.2.1 P.2.2)
      ∧ (P.1.getD 4 []).length = 2 * k ∧ (P.1.getD 5 []).length = a.length + b.length - 5 * k := by
  have no : false = true → ∀ x y : List Nat, x = y := fun h => by cases h
  have pa0 : (a.take k).length = k := by simp; omega
  have pb0 : (b.take k).length = k := by simp; omega
  have pa3 : (a.drop (3 * k)).length = a.length - 3 * k := by simp
  have pb2 : (b.drop (2 * k)).length = b.length - 2 * k := by simp
  obtain ⟨v4, l4, L4⟩ := hm false (a.take k) (b.take k) (fun h => no h _ _) (ha.take k) (hb.take k) (by omega) (by omega)
  have c5 : let q := if (b.drop (2 * k)).length ≤ (a.drop (3 * k)).length then mul false (a.drop (3 * k)) (b.drop (2 * k))
        else mul false (b.drop (2 * k)) (a.drop (3 * k))
      value (2 ^ 64) q = value (2 ^ 64) (a.drop (3 * k)) * value (2 ^ 64) (b.drop (2 * k)) ∧ q.length = a.length + b.length - 5 * k
        ∧ Limbs (2 ^ 64) q := by
    intro q
    simp only [q]
    split
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (ha.drop (3 * k)) (hb.drop (2 * k)) c (by omega)
      exact ⟨v, by rw [l]; omega, L⟩
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (hb.drop (2 * k)) (ha.drop (3 * k)) (by omega) (by omega)
      exact ⟨by rw [v, Nat.mul_comm], by rw [l]; omega, L⟩
  have l4' : (mul false (a.take k) (b.take k)).length = 2 * k := by rw [l4, pa0, pb0]; omega
  have l4'' : (mul false (a.take k) (b.take k)).length ≤ 2 * k + 2 := by rw [l4']; omega
  obtain ⟨v5, l5, L5⟩ := c5
  have l5' : (if (b.drop (2 * k)).length ≤ (a.drop (3 * k)).length then mul false (a.drop (3 * k)) (b.drop (2 * k))
      else mul false (b.drop (2 * k)) (a.drop (3 * k))).length ≤ 2 * k + 2 := by rw [l5]; omega
  have q1 : ((a.drop k).take k).length = k := by simp; omega
  have q2 : ((a.drop (2 * k)).take k).length = k := by simp; omega
  have q3 : (a.drop (3 * k)).length ≤ k := by simp; omega
  have r1 : ((b.drop k).take k).length = k := by simp; omega
  have r2 : (b.drop (2 * k)).length ≤ k := by simp; omega
  clear l4 pa3 pb2
  have K := fun {x : List Nat} (hx : Limbs (2 ^ 64) x) (lx : x.length ≤ k) => part_lt (k := k) hx lx
  have bA0 := K (ha.take k) (by omega); have bA1 := K ((ha.drop k).take k) (by omega); have bA2 := K ((ha.drop (2 * k)).take k) (by omega)
  have bA3 := K (ha.drop (3 * k)) q3; have bB0 := K (hb.take k) (by omega); have bB1 := K ((hb.drop k).take k) (by omega)
  have bB2 := K (hb.drop (2 * k)) r2
  have hN : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have xa := atOne_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k) (ha.drop (3 * k)) pa0 q1 (by omega) q3
  have xb := atOne_right (w := 64) (k := k) (by omega) (hb.take k) ((hb.drop k).take k) (hb.drop (2 * k)) (Limbs.nil) pb0 r1 r2 (by simp)
  have parts1 : ∀ x ∈ [a.take k], Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by intro x hx; simp at hx; subst hx; exact ⟨ha.take k, by omega⟩
  have parts1' : ∀ x ∈ [(a.drop k).take k], Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by intro x hx; simp at hx; subst hx; exact ⟨(ha.drop k).take k, by omega⟩
  have parts2 : ∀ x ∈ [b.take k], Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by intro x hx; simp at hx; subst hx; exact ⟨hb.take k, by omega⟩
  have none : ∀ x ∈ ([] : List (List Nat)), Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by intro x hx; simp at hx
  generalize hK : (2 ^ 64) ^ k = KK at *
  have x2 := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) ((ha.drop (2 * k)).take k) (by omega)
    (ha.drop (3 * k)) q3 parts1 parts1'
    (E := 4 * value (2 ^ 64) ((a.drop (2 * k)).take k) + value (2 ^ 64) (a.take k))
    (O := 4 * value (2 ^ 64) (a.drop (3 * k)) + value (2 ^ 64) ((a.drop k).take k))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; have : 65536 * KK ≤ 2 ^ 64 * KK := Nat.mul_le_mul_right _ (by decide); simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have y2 := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (hb.drop (2 * k)) r2
    ((hb.drop k).take k) (by omega) parts2 none
    (E := 4 * value (2 ^ 64) (b.drop (2 * k)) + value (2 ^ 64) (b.take k)) (O := value (2 ^ 64) ((b.drop k).take k))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map])
    (by rw [hN]; have : 65536 * KK ≤ 2 ^ 64 * KK := Nat.mul_le_mul_right _ (by decide); simp only [Nat.pow_zero, Nat.pow_one]; omega)
  simp only [toom43Products, coeffs43]
  generalize atOne 64 (a.take k) ((a.drop k).take k) ((a.drop (2 * k)).take k) (a.drop (3 * k)) = o at *
  generalize atOne 64 (b.take k) ((b.drop k).take k) (b.drop (2 * k)) [] = ob at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [(a.drop (2 * k)).take k, a.take k]) (horner 64 2 k [a.drop (3 * k), (a.drop k).take k]) = t at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [b.drop (2 * k), b.take k]) (horner 64 2 k [(b.drop k).take k]) = tb at *
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := xa
  obtain ⟨ob1, obm, obs, obl1, oblm, obL1, obLm⟩ := xb
  obtain ⟨t1, tm, ts, tl1, tlm, tL1, tLm⟩ := x2
  obtain ⟨tb1, tbm, tbs, tbl1, tblm, tbL1, tbLm⟩ := y2
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm false t.1 tb.1 (fun h => no h _ _) tL1 tbL1 (Nat.le_of_eq (by rw [tl1, tbl1])) (Nat.le_of_eq tl1)
  obtain ⟨v1, l1, L1⟩ := hm false t.2.1 tb.2.1 (fun h => no h _ _) tLm tbLm (Nat.le_of_eq (by rw [tlm, tblm])) (Nat.le_of_eq tlm)
  obtain ⟨v2, l2, L2⟩ := hm false o.1 ob.1 (fun h => no h _ _) oL1 obL1 (Nat.le_of_eq (by rw [ol1, obl1])) (Nat.le_of_eq ol1)
  obtain ⟨v3, l3, L3⟩ := hm false o.2.1 ob.2.1 (fun h => no h _ _) oLm obLm (Nat.le_of_eq (by rw [olm, oblm])) (Nat.le_of_eq olm)
  rw [tl1, tbl1, kk] at l0
  rw [tlm, tblm, kk] at l1
  rw [ol1, obl1, kk] at l2
  rw [olm, oblm, kk] at l3
  generalize mul false t.1 tb.1 = p0 at *
  generalize mul false t.2.1 tb.2.1 = p1 at *
  generalize mul false o.1 ob.1 = p2 at *
  generalize mul false o.2.1 ob.2.1 = p3 at *
  generalize mul false (a.take k) (b.take k) = p4 at *
  generalize (if (b.drop (2 * k)).length ≤ (a.drop (3 * k)).length then mul false (a.drop (3 * k)) (b.drop (2 * k))
    else mul false (b.drop (2 * k)) (a.drop (3 * k))) = p5 at *
  simp only [value] at ob1 obm obs
  push_cast at ob1 obm obs
  simp only [Int.add_zero, Int.sub_zero] at ob1 obm obs
  simp only [Int.pow_zero, Int.pow_one, Int.one_mul] at t1 tm ts tb1 tbm tbs
  push_cast at t1 tm ts tb1 tbm tbs
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) ((a.drop (2 * k)).take k) = A2 at *
  generalize value (2 ^ 64) (a.drop (3 * k)) = A3 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  refine ⟨?_, l4', l5⟩
  apply holds_six
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [t1, tb1]; exact form43_two A0 A1 A2 A3 B0 B1 B2
  · refine ⟨l1, L1, by split <;> rfl, ?_⟩
    rw [v1]; push_cast; rw [tm, tbm, abs_mul_abs, ts, tbs]
    by_cases hc : (decide ((4 * (A2 : Int) + A0) - 2 * (4 * A3 + A1) < 0) != decide ((4 * (B2 : Int) + B0) - 2 * B1 < 0)) = true
    · simp only [hc, ite_true]; exact (form43_minusTwo A0 A1 A2 A3 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form43_minusTwo A0 A1 A2 A3 B0 B1 B2).1
  · refine ⟨l2, L2, rfl, ?_⟩
    rw [v2]; push_cast; rw [o1, ob1]; exact form43_one A0 A1 A2 A3 B0 B1 B2
  · refine ⟨l3, L3, by split <;> rfl, ?_⟩
    rw [v3]; push_cast; rw [om, obm, abs_mul_abs, os, obs]
    by_cases hc : (decide ((A0 : Int) - A1 + A2 - A3 < 0) != decide ((B0 : Int) - B1 + B2 < 0)) = true
    · simp only [hc, ite_true]; exact (form43_minusOne A0 A1 A2 A3 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form43_minusOne A0 A1 A2 A3 B0 B1 B2).1
  · refine ⟨l4'', L4, rfl, ?_⟩
    rw [v4]; exact (form43_ends A0 A1 A2 A3 B0 B1 B2).1
  · refine ⟨l5', L5, rfl, ?_⟩
    rw [v5]; exact (form43_ends A0 A1 A2 A3 B0 B1 B2).2

/-- **`interpolate43`'s last lines give the product** from its coefficients, modulo `β^N`. -/
theorem recompose43_right {w k N : Nat} (hw : 0 < w) {v : List (List Nat)} {C0 C1 C2 C3 C4 C5 : Nat} (hN : 5 * k ≤ N)
    (e0 : (v.getD 0 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 0 []) ∧ value (2 ^ w) (v.getD 0 []) = C4)
    (e1 : (v.getD 1 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 1 []) ∧ value (2 ^ w) (v.getD 1 []) = C3)
    (e2 : (v.getD 2 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 2 []) ∧ value (2 ^ w) (v.getD 2 []) = C2)
    (e3 : (v.getD 3 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 3 []) ∧ value (2 ^ w) (v.getD 3 []) = C1)
    (e4 : (v.getD 4 []).length = 2 * k ∧ Limbs (2 ^ w) (v.getD 4 []) ∧ value (2 ^ w) (v.getD 4 []) = C0)
    (e5 : (v.getD 5 []).length = N - 5 * k ∧ Limbs (2 ^ w) (v.getD 5 []) ∧ value (2 ^ w) (v.getD 5 []) = C5) :
    (∃ c : Int, (value (2 ^ w) (recompose43 w k v) : Int)
        = C0 + ((2 ^ w) ^ k : Nat) * C1 + ((2 ^ w) ^ k : Nat) ^ 2 * C2 + ((2 ^ w) ^ k : Nat) ^ 3 * C3 + ((2 ^ w) ^ k : Nat) ^ 4 * C4
          + ((2 ^ w) ^ k : Nat) ^ 5 * C5 + c * ((2 ^ w) ^ N : Nat))
      ∧ (recompose43 w k v).length = N ∧ Limbs (2 ^ w) (recompose43 w k v) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [recompose43]
  generalize v.getD 0 [] = u0 at *
  generalize v.getD 1 [] = u1 at *
  generalize v.getD 2 [] = u2 at *
  generalize v.getD 3 [] = u3 at *
  generalize v.getD 4 [] = u4 at *
  generalize v.getD 5 [] = u5 at *
  obtain ⟨l0, L0, v0⟩ := e0
  obtain ⟨l1, L1, v1⟩ := e1
  obtain ⟨l2, L2, v2⟩ := e2
  obtain ⟨l3, L3, v3⟩ := e3
  obtain ⟨l4, L4, v4⟩ := e4
  obtain ⟨l5, L5, v5⟩ := e5
  have rl : (u4 ++ List.replicate (3 * k) 0 ++ u5).length = N := by simp only [List.length_append, List.length_replicate, l4, l5]; omega
  have rL : Limbs (2 ^ w) (u4 ++ List.replicate (3 * k) 0 ++ u5) := Limbs.append.2 ⟨Limbs.append.2 ⟨L4, Limbs.zeros (by omega) _⟩, L5⟩
  have rv : value (2 ^ w) (u4 ++ List.replicate (3 * k) 0 ++ u5) = value (2 ^ w) u4 + (2 ^ w) ^ (5 * k) * value (2 ^ w) u5 := by
    rw [value_append, value_append, value_zeros]
    simp only [List.length_append, List.length_replicate, l4]
    rw [show 2 * k + 3 * k = 5 * k by omega]; omega
  generalize u4 ++ List.replicate (3 * k) 0 ++ u5 = r at *
  obtain ⟨⟨c1, a1⟩, al1, aL1⟩ := addAt_mod h1 rL L3 (by omega : k ≤ r.length)
  generalize addAt (2 ^ w) r k u3 = r1 at *
  obtain ⟨⟨c2, a2⟩, al2, aL2⟩ := addAt_mod h1 aL1 L2 (by omega : 2 * k ≤ r1.length)
  generalize addAt (2 ^ w) r1 (2 * k) u2 = r2 at *
  obtain ⟨⟨c3, a3⟩, al3, aL3⟩ := addAt_mod h1 aL2 L1 (by omega : 3 * k ≤ r2.length)
  generalize addAt (2 ^ w) r2 (3 * k) u1 = r3 at *
  obtain ⟨⟨c4, a4⟩, al4, aL4⟩ := addAt_mod h1 aL3 L0 (by omega : 4 * k ≤ r3.length)
  refine ⟨⟨c1 + c2 + c3 + c4, ?_⟩, by omega, aL4⟩
  rw [al3, al2, al1, rl] at a4
  rw [al2, al1, rl] at a3
  rw [al1, rl] at a2
  rw [rl] at a1
  have pw : ∀ j, (2 ^ w) ^ (j * k) = ((2 ^ w) ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [pw 5] at rv
  rw [pw 2] at a2
  rw [pw 3] at a3
  rw [pw 4] at a4
  generalize (2 ^ w) ^ k = K at *
  generalize (2 ^ w) ^ N = P at *
  have rv' : (value (2 ^ w) r : Int) = value (2 ^ w) u4 + (K : Int) ^ 5 * value (2 ^ w) u5 := by exact_mod_cast rv
  push_cast at a1 a2 a3 a4 ⊢
  rw [← v0, ← v1, ← v2, ← v3, ← v4, ← v5, a4, a3, a2, a1, rv']
  grind

/-- Six numbers as a list of them. -/
theorem sixOf {α : Type} {l : List α} (h : l.length = 6) : ∃ x0 x1 x2 x3 x4 x5, l = [x0, x1, x2, x3, x4, x5] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5], _ => exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩

/-- The coefficients of the product of a number's quarters and another one's thirds are below three times the square of `β^k`. -/
theorem coeffs43_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 4 * k) (kb : b.length ≤ 3 * k) :
    ∀ x ∈ coeffs43 (2 ^ 64) k a b, x < 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have a0 := part_lt (k := k) (ha.take k) (by simp only [List.length_take]; omega)
  have a1 := part_lt (k := k) ((ha.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a2 := part_lt (k := k) ((ha.drop (2 * k)).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have a3 := part_lt (k := k) (ha.drop (3 * k)) (by simp only [List.length_drop]; omega)
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) ((hb.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b2 := part_lt (k := k) (hb.drop (2 * k)) (by simp only [List.length_drop]; omega)
  simp only [coeffs43]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (a.take k) = A0 at *
  generalize value (2 ^ 64) ((a.drop k).take k) = A1 at *
  generalize value (2 ^ 64) ((a.drop (2 * k)).take k) = A2 at *
  generalize value (2 ^ 64) (a.drop (3 * k)) = A3 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0; have := m a1 b2
  have := m a2 b1; have := m a3 b0; have := m a2 b2; have := m a3 b1; have := m a3 b2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Room for Toom-4/3's exact divisions. -/
theorem room43 (k : Nat) : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) * (2 ^ 128 / 4) ≤ (2 ^ 64) ^ (2 * k + 2) := by
  rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide,
    show (2 : Nat) ^ 128 / 4 = 2 ^ 126 by decide]
  generalize (2 ^ 64) ^ k = K
  have h : 3 * 2 ^ 126 ≤ (2 : Nat) ^ 128 := by decide
  have := Nat.mul_le_mul_left (K * K) h
  rw [Nat.mul_comm 3 (K * K), Nat.mul_assoc]
  exact this

/-- The product of a number in quarters and one in thirds by the coefficients. -/
theorem coeffs43_sum {β k : Nat} {a b : List Nat} (ka : 3 * k ≤ a.length) (kb : 2 * k ≤ b.length) :
    (coeffs43 β k a b).getD 0 0 + β ^ k * (coeffs43 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs43 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs43 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs43 β k a b).getD 4 0 + (β ^ k) ^ 5 * (coeffs43 β k a b).getD 5 0
      = value β a * value β b := by
  have p2 : β ^ (2 * k) = (β ^ k) ^ 2 := by rw [show 2 * k = k * 2 by omega, Nat.pow_mul]
  have p3 : β ^ (3 * k) = (β ^ k) ^ 3 := by rw [show 3 * k = k * 3 by omega, Nat.pow_mul]
  rw [quarters ka, thirds kb, p2, p3]
  show _ = _
  simp only [coeffs43, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (a.take k) = A0
  generalize value β ((a.drop k).take k) = A1
  generalize value β ((a.drop (2 * k)).take k) = A2
  generalize value β (a.drop (3 * k)) = A3
  generalize value β (b.take k) = B0
  generalize value β ((b.drop k).take k) = B1
  generalize value β (b.drop (2 * k)) = B2
  grind

/-- **`toom43` is the product,** for a number of more than three quarters `k` and at most four, and one of more than `2k` limbs and at most `3k`. -/
theorem toom43_right : Gives43 (2 ^ 64) (toom43 64) := by
  intro mul a b hm ha hb big m2 m3
  simp only [toom43]
  generalize hk : (a.length + 3) / 4 = k at hm big m2 m3 ⊢
  have k4 : a.length ≤ 4 * k := by omega
  have bnd := coeffs43_lt (k := k) ha hb k4 m3
  obtain ⟨H, l4, l5⟩ := toom43Products_right hm ha hb big k4 m2 m3
  have F := exec_right (by decide) (by decide) bnd (room43 k)
    (toom43Steps (toom43Products 64 mul k a b).2.1 (toom43Products 64 mul k a b).2.2) H (toom43Steps_right _ _)
  generalize toom43Products 64 mul k a b = P at H F l4 l5 ⊢
  generalize exec 64 P.1 (toom43Steps P.2.1 P.2.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, p5, hP⟩ := sixOf (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, v5, hV⟩ := sixOf (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l4 l5 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4, v5].take 4 ++ [p0, p1, p2, p3, p4, p5].drop 4 = [v0, v1, v2, v3, p4, p5] := rfl
  rw [ev]
  have cap : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room43 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 6) : (coeffs43 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs43 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs43]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 4) (by decide)) (by simp [coeffs43, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 3) (by decide)) (by simp [coeffs43, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 2) (by decide)) (by simp [coeffs43, Form.eval])
  obtain ⟨o3, ol3, oL3⟩ := F.out (i := 3) (by decide) (below (i := 1) (by decide)) (by simp [coeffs43, Form.eval])
  obtain ⟨_, r4⟩ := H.read 4 (by decide) (by simp)
  obtain ⟨_, r5⟩ := H.read 5 (by decide) (by simp)
  have L4 := H.limbs 4 (by simp)
  have L5 := H.limbs 5 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 o3 ol3 oL3 r4 r5 L4 L5 l4 l5
  have v4' : value (2 ^ 64) p4 = (coeffs43 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom43Forms P.2.1 P.2.2).getD 4 []).eval (coeffs43 (2 ^ 64) k a b) = (((coeffs43 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom43Forms, coeffs43, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r4; exact_mod_cast r4
  have v5' : value (2 ^ 64) p5 = (coeffs43 (2 ^ 64) k a b).getD 5 0 := by
    have e : ((toom43Forms P.2.1 P.2.2).getD 5 []).eval (coeffs43 (2 ^ 64) k a b) = (((coeffs43 (2 ^ 64) k a b).getD 5 0 : Nat) : Int) := by
      simp only [toom43Forms, coeffs43, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r5; exact_mod_cast r5
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose43_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, v3, p4, p5]) (by decide)
    (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨ol3, oL3, o3⟩ ⟨l4, L4, v4'⟩ ⟨l5, L5, v5'⟩
  have t := coeffs43_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs43 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs43 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs43 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs43 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs43 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (coeffs43 (2 ^ 64) k a b).getD 5 0 = C5 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose43 64 k [v0, v1, v2, v3, p4, p5]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 + K ^ 5 * C5 : Nat) : Int) = ((VA * VB : Nat) : Int) := by rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-5/3: a number in five parts by one in three, by Toom-4's steps -/

/-- `fifths`: the parts of `k` limbs, and the highest one. -/
def fifth (k : Nat) (a : List Nat) (i : Nat) : List Nat := if i < 4 then (a.drop (i * k)).take k else a.drop (4 * k)

/-- `toom53`'s products: at 2, 1, −1, 1/2 and −1/2 (both times 64), as Toom-4's steps take them, and those of the lowest parts and of the highest; and
whether the values at −1 and at −1/2 of the product are below 0. -/
def toom53Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (k : Nat) (a b : List Nat) : List (List Nat) × Bool × Bool :=
  let x := fifth k a
  let b0 := b.take k
  let b1 := (b.drop k).take k
  let b2 := b.drop (2 * k)
  let o := evenOdd w 0 1 0 (horner w 0 k [x 4, x 2, x 0]) (horner w 0 k [x 3, x 1])
  let ob := atOne w b0 b1 b2 []
  let h := evenOdd w 0 1 1 (horner w 2 k [x 0, x 2, x 4]) (horner w 2 k [x 1, x 3])
  let hb := evenOdd w 0 1 1 (horner w 2 k [b0, b2]) (horner w 2 k [b1])
  ([mul false (horner w 1 k [x 4, x 3, x 2, x 1, x 0]) (horner w 1 k [b2, b1, b0]), mul false o.1 ob.1, mul false o.2.1 ob.2.1, mul false h.1 hb.1,
    mul false h.2.1 hb.2.1, mul false (x 0) b0, if b2.length ≤ (x 4).length then mul false (x 4) b2 else mul false b2 (x 4)],
    o.2.2 != ob.2.2, h.2.2 != hb.2.2)

/-- `toom53`: the products, Toom-4's steps (`interpolate`), and the coefficients where they go. -/
def toom53 (w : Nat) : Way := fun mul _ a b =>
  let k := (a.length + 4) / 5
  let p := toom53Products w mul k a b
  let v := exec w p.1 (toom4Steps p.2.1 p.2.2)
  recompose4 w k (v.take 5 ++ p.1.drop 5)

/-- The coefficients of the product of a number's fifths and another one's thirds. -/
def coeffs53 (β k : Nat) (a b : List Nat) : List Nat :=
  let A := fun i => value β (fifth k a i)
  let b0 := value β (b.take k)
  let b1 := value β ((b.drop k).take k)
  let b2 := value β (b.drop (2 * k))
  [A 0 * b0, A 0 * b1 + A 1 * b0, A 0 * b2 + A 1 * b1 + A 2 * b0, A 1 * b2 + A 2 * b1 + A 3 * b0, A 2 * b2 + A 3 * b1 + A 4 * b0,
    A 3 * b2 + A 4 * b1, A 4 * b2]

abbrev cs53 (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) : List Nat :=
  [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A1 * B2 + A2 * B1 + A3 * B0, A2 * B2 + A3 * B1 + A4 * B0, A3 * B2 + A4 * B1, A4 * B2]

theorem form53_two (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) :
    (16 * (A4 : Int) + 8 * A3 + 4 * A2 + 2 * A1 + A0) * (4 * (B2 : Int) + 2 * B1 + B0)
      = Form.eval [1, 2, 4, 8, 16, 32, 64] (cs53 A0 A1 A2 A3 A4 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form53_one (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) :
    (((A4 : Int) + A2 + A0) + (A3 + A1)) * ((B0 : Int) + B1 + B2) = Form.eval [1, 1, 1, 1, 1, 1, 1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form53_minusOne (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) :
    (((A4 : Int) + A2 + A0) - (A3 + A1)) * ((B0 : Int) - B1 + B2) = Form.eval [1, -1, 1, -1, 1, -1, 1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2)
      ∧ -((((A4 : Int) + A2 + A0) - (A3 + A1)) * ((B0 : Int) - B1 + B2)) = Form.eval [-1, 1, -1, 1, -1, 1, -1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form53_half (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) :
    ((16 * (A0 : Int) + 4 * A2 + A4) + 2 * (4 * A1 + A3)) * ((4 * (B0 : Int) + B2) + 2 * B1)
      = Form.eval [64, 32, 16, 8, 4, 2, 1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form53_minusHalf (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) :
    ((16 * (A0 : Int) + 4 * A2 + A4) - 2 * (4 * A1 + A3)) * ((4 * (B0 : Int) + B2) - 2 * B1)
        = Form.eval [64, -32, 16, -8, 4, -2, 1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2)
      ∧ -(((16 * (A0 : Int) + 4 * A2 + A4) - 2 * (4 * A1 + A3)) * ((4 * (B0 : Int) + B2) - 2 * B1))
        = Form.eval [-64, 32, -16, 8, -4, 2, -1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form53_ends (A0 A1 A2 A3 A4 B0 B1 B2 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0, 0, 0] (cs53 A0 A1 A2 A3 A4 B0 B1 B2)
      ∧ ((A4 * B2 : Nat) : Int) = Form.eval [0, 0, 0, 0, 0, 0, 1] (cs53 A0 A1 A2 A3 A4 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- `horner` over five parts by 2s, and over three: the values at 2 of a number in fifths and of one in thirds. -/
theorem atTwo53_right {k : Nat} {p0 p1 p2 p3 p4 : List Nat} (L0 : Limbs (2 ^ 64) p0) (L1 : Limbs (2 ^ 64) p1) (L2 : Limbs (2 ^ 64) p2)
    (L3 : Limbs (2 ^ 64) p3) (L4 : Limbs (2 ^ 64) p4) (l0 : p0.length ≤ k) (l1 : p1.length ≤ k) (l2 : p2.length ≤ k) (l3 : p3.length ≤ k)
    (l4 : p4.length ≤ k) :
    (value (2 ^ 64) (horner 64 1 k [p0, p1, p2, p3, p4]) : Int) = 16 * (value (2 ^ 64) p0 : Int) + 8 * value (2 ^ 64) p1 + 4 * value (2 ^ 64) p2
        + 2 * value (2 ^ 64) p3 + value (2 ^ 64) p4
      ∧ (horner 64 1 k [p0, p1, p2, p3, p4]).length = k + 1 ∧ Limbs (2 ^ 64) (horner 64 1 k [p0, p1, p2, p3, p4]) := by
  have K0 := part_lt L0 l0; have K1 := part_lt L1 l1; have K2 := part_lt L2 l2; have K3 := part_lt L3 l3; have K4 := part_lt L4 l4
  have hN : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  generalize (2 ^ 64) ^ k = K at *
  have parts : ∀ x ∈ [p1, p2, p3, p4], Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨L1, by omega⟩
    · exact ⟨L2, by omega⟩
    · exact ⟨L3, by omega⟩
    · exact ⟨L4, by omega⟩
  have hs : hornerSum 1 (value (2 ^ 64) p0) ([p1, p2, p3, p4].map (fun p => (value (2 ^ 64) p : Int)))
      = 16 * (value (2 ^ 64) p0 : Int) + 8 * value (2 ^ 64) p1 + 4 * value (2 ^ 64) p2 + 2 * value (2 ^ 64) p3 + value (2 ^ 64) p4 := by
    simp only [hornerSum, List.map]; grind
  have fit : 16 * value (2 ^ 64) p0 + 8 * value (2 ^ 64) p1 + 4 * value (2 ^ 64) p2 + 2 * value (2 ^ 64) p3 + value (2 ^ 64) p4
      < 2 ^ 64 * K := by omega
  obtain ⟨v, l, L⟩ := horner_right (S := 1) (by omega) L0 l0 parts (by rw [hs, hN]; omega) (by rw [hs]; omega)
  rw [hs] at v
  exact ⟨v, l, L⟩

theorem atTwo3_right {k : Nat} {p0 p1 p2 : List Nat} (L0 : Limbs (2 ^ 64) p0) (L1 : Limbs (2 ^ 64) p1) (L2 : Limbs (2 ^ 64) p2)
    (l0 : p0.length ≤ k) (l1 : p1.length ≤ k) (l2 : p2.length ≤ k) :
    (value (2 ^ 64) (horner 64 1 k [p0, p1, p2]) : Int) = 4 * (value (2 ^ 64) p0 : Int) + 2 * value (2 ^ 64) p1 + value (2 ^ 64) p2
      ∧ (horner 64 1 k [p0, p1, p2]).length = k + 1 ∧ Limbs (2 ^ 64) (horner 64 1 k [p0, p1, p2]) := by
  have K0 := part_lt L0 l0; have K1 := part_lt L1 l1; have K2 := part_lt L2 l2
  have hN : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  generalize (2 ^ 64) ^ k = K at *
  have parts : ∀ x ∈ [p1, p2], Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨L1, by omega⟩
    · exact ⟨L2, by omega⟩
  have hs : hornerSum 1 (value (2 ^ 64) p0) ([p1, p2].map (fun p => (value (2 ^ 64) p : Int)))
      = 4 * (value (2 ^ 64) p0 : Int) + 2 * value (2 ^ 64) p1 + value (2 ^ 64) p2 := by
    simp only [hornerSum, List.map]; grind
  have fit : 4 * value (2 ^ 64) p0 + 2 * value (2 ^ 64) p1 + value (2 ^ 64) p2 < 2 ^ 64 * K := by omega
  obtain ⟨v, l, L⟩ := horner_right (S := 1) (by omega) L0 l0 parts (by rw [hs, hN]; omega) (by rw [hs]; omega)
  rw [hs] at v
  exact ⟨v, l, L⟩

/-- **`toom53`'s products are the values of the forms** that Toom-4's steps start from, at the coefficients of the product. -/
theorem toom53Products_right {mul : Bool → List Nat → List Nat → List Nat} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (k4 : 4 * k < a.length) (k5 : a.length ≤ 5 * k) (m2 : 2 * k < b.length) (m3 : b.length ≤ 3 * k) :
    let P := toom53Products 64 mul k a b
    Holds 64 5 (2 * k + 2) (coeffs53 (2 ^ 64) k a b) P.1 (toom4Forms P.2.1 P.2.2)
      ∧ (P.1.getD 5 []).length = 2 * k ∧ (P.1.getD 6 []).length = a.length + b.length - 6 * k := by
  have no : false = true → ∀ x y : List Nat, x = y := fun h => by cases h
  have xL : ∀ i, Limbs (2 ^ 64) (fifth k a i) := by
    intro i; simp only [fifth]; split
    · exact (ha.drop _).take _
    · exact ha.drop _
  have xl : ∀ i, (fifth k a i).length ≤ k := by
    intro i; simp only [fifth]; split
    · simp only [List.length_take]; exact Nat.min_le_left _ _
    · simp; omega
  have x0l : (fifth k a 0).length = k := by simp [fifth]; omega
  have x4l : (fifth k a 4).length = a.length - 4 * k := by simp [fifth]
  have pb0 : (b.take k).length = k := by simp; omega
  have r1 : ((b.drop k).take k).length = k := by simp; omega
  have r2 : (b.drop (2 * k)).length ≤ k := by simp; omega
  have pb2 : (b.drop (2 * k)).length = b.length - 2 * k := by simp
  obtain ⟨v5, l5, L5⟩ := hm false (fifth k a 0) (b.take k) (fun h => no h _ _) (xL 0) (hb.take k) (by omega) (by omega)
  have c6 : let q := if (b.drop (2 * k)).length ≤ (fifth k a 4).length then mul false (fifth k a 4) (b.drop (2 * k))
        else mul false (b.drop (2 * k)) (fifth k a 4)
      value (2 ^ 64) q = value (2 ^ 64) (fifth k a 4) * value (2 ^ 64) (b.drop (2 * k)) ∧ q.length = a.length + b.length - 6 * k
        ∧ Limbs (2 ^ 64) q := by
    intro q
    simp only [q]
    split
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (xL 4) (hb.drop (2 * k)) c (by omega)
      exact ⟨v, by rw [l]; omega, L⟩
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (hb.drop (2 * k)) (xL 4) (by omega) (by omega)
      exact ⟨by rw [v, Nat.mul_comm], by rw [l]; omega, L⟩
  have l5' : (mul false (fifth k a 0) (b.take k)).length = 2 * k := by rw [l5, x0l, pb0]; omega
  have l5'' : (mul false (fifth k a 0) (b.take k)).length ≤ 2 * k + 2 := by rw [l5']; omega
  obtain ⟨v6, l6, L6⟩ := c6
  have l6' : (if (b.drop (2 * k)).length ≤ (fifth k a 4).length then mul false (fifth k a 4) (b.drop (2 * k))
      else mul false (b.drop (2 * k)) (fifth k a 4)).length ≤ 2 * k + 2 := by rw [l6]; omega
  clear l5 pb2
  have bK := fun {x : List Nat} (hx : Limbs (2 ^ 64) x) (lx : x.length ≤ k) => part_lt (k := k) hx lx
  have bA := fun i => bK (xL i) (xl i)
  have bA0 := bA 0; have bA1 := bA 1; have bA2 := bA 2; have bA3 := bA 3; have bA4 := bA 4
  have bB0 := bK (hb.take k) (by omega); have bB1 := bK ((hb.drop k).take k) (by omega); have bB2 := bK (hb.drop (2 * k)) r2
  have hN : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have xb := atOne_right (w := 64) (k := k) (by omega) (hb.take k) ((hb.drop k).take k) (hb.drop (2 * k)) (Limbs.nil) pb0 r1 r2 (by simp)
  have t2 := atTwo53_right (k := k) (xL 4) (xL 3) (xL 2) (xL 1) (xL 0) (xl 4) (xl 3) (xl 2) (xl 1) (xl 0)
  have t2b := atTwo3_right (k := k) (hb.drop (2 * k)) ((hb.drop k).take k) (hb.take k) r2 (by omega) (by omega)
  have ps : ∀ (l : List (List Nat)), (∀ x ∈ l, Limbs (2 ^ 64) x ∧ x.length ≤ k) → ∀ x ∈ l, Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 :=
    fun l h x hx => ⟨(h x hx).1, by have := (h x hx).2; omega⟩
  have mem2 : ∀ (p q : List Nat), Limbs (2 ^ 64) p → p.length ≤ k → Limbs (2 ^ 64) q → q.length ≤ k →
      ∀ x ∈ [p, q], Limbs (2 ^ 64) x ∧ x.length ≤ k := by
    intro p q Lp lp Lq lq x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨Lp, lp⟩
    · exact ⟨Lq, lq⟩
  have mem1 : ∀ (p : List Nat), Limbs (2 ^ 64) p → p.length ≤ k → ∀ x ∈ [p], Limbs (2 ^ 64) x ∧ x.length ≤ k := by
    intro p Lp lp x hx; simp at hx; subst hx; exact ⟨Lp, lp⟩
  have none : ∀ x ∈ ([] : List (List Nat)), Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by intro x hx; simp at hx
  generalize hK : (2 ^ 64) ^ k = KK at *
  have big : 65536 * KK ≤ 2 ^ 64 * KK := Nat.mul_le_mul_right _ (by decide)
  have x1 := evenOddOf_right (w := 64) (k := k) (S := 0) (A := 0) (B := 0) (by omega) (by omega) (by omega) (xL 4) (xl 4) (xL 3) (xl 3)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 0) (xl 0))) (ps _ (mem1 _ (xL 1) (xl 1)))
    (E := value (2 ^ 64) (fifth k a 4) + value (2 ^ 64) (fifth k a 2) + value (2 ^ 64) (fifth k a 0))
    (O := value (2 ^ 64) (fifth k a 3) + value (2 ^ 64) (fifth k a 1))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero]; omega)
  have xh := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (xL 0) (xl 0) (xL 1) (xl 1)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 4) (xl 4))) (ps _ (mem1 _ (xL 3) (xl 3)))
    (E := 16 * value (2 ^ 64) (fifth k a 0) + 4 * value (2 ^ 64) (fifth k a 2) + value (2 ^ 64) (fifth k a 4))
    (O := 4 * value (2 ^ 64) (fifth k a 1) + value (2 ^ 64) (fifth k a 3))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have yh := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (hb.take k) (by omega)
    ((hb.drop k).take k) (by omega) (ps _ (mem1 _ (hb.drop (2 * k)) r2)) none
    (E := 4 * value (2 ^ 64) (b.take k) + value (2 ^ 64) (b.drop (2 * k))) (O := value (2 ^ 64) ((b.drop k).take k))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map])
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  simp only [toom53Products, coeffs53]
  generalize evenOdd 64 0 (0 + 1) 0 (horner 64 0 k [fifth k a 4, fifth k a 2, fifth k a 0]) (horner 64 0 k [fifth k a 3, fifth k a 1]) = o at *
  generalize atOne 64 (b.take k) ((b.drop k).take k) (b.drop (2 * k)) [] = ob at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [fifth k a 0, fifth k a 2, fifth k a 4]) (horner 64 2 k [fifth k a 1, fifth k a 3]) = h at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [b.take k, b.drop (2 * k)]) (horner 64 2 k [(b.drop k).take k]) = hb at *
  generalize horner 64 1 k [fifth k a 4, fifth k a 3, fifth k a 2, fifth k a 1, fifth k a 0] = a2 at *
  generalize horner 64 1 k [b.drop (2 * k), (b.drop k).take k, b.take k] = b2 at *
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := x1
  obtain ⟨ob1, obm, obs, obl1, oblm, obL1, obLm⟩ := xb
  obtain ⟨h1, hm', hs, hl1, hlm, hL1, hLm⟩ := xh
  obtain ⟨hb1, hbm, hbs, hbl1, hblm, hbL1, hbLm⟩ := yh
  obtain ⟨a2v, a2l, a2L⟩ := t2
  obtain ⟨b2v, b2l, b2L⟩ := t2b
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm false a2 b2 (fun h => no h _ _) a2L b2L (Nat.le_of_eq (by rw [a2l, b2l])) (Nat.le_of_eq a2l)
  obtain ⟨v1, l1, L1⟩ := hm false o.1 ob.1 (fun h => no h _ _) oL1 obL1 (Nat.le_of_eq (by rw [ol1, obl1])) (Nat.le_of_eq ol1)
  obtain ⟨v2, l2, L2⟩ := hm false o.2.1 ob.2.1 (fun h => no h _ _) oLm obLm (Nat.le_of_eq (by rw [olm, oblm])) (Nat.le_of_eq olm)
  obtain ⟨v3, l3, L3⟩ := hm false h.1 hb.1 (fun h => no h _ _) hL1 hbL1 (Nat.le_of_eq (by rw [hl1, hbl1])) (Nat.le_of_eq hl1)
  obtain ⟨v4, l4, L4⟩ := hm false h.2.1 hb.2.1 (fun h => no h _ _) hLm hbLm (Nat.le_of_eq (by rw [hlm, hblm])) (Nat.le_of_eq hlm)
  rw [a2l, b2l, kk] at l0
  rw [ol1, obl1, kk] at l1
  rw [olm, oblm, kk] at l2
  rw [hl1, hbl1, kk] at l3
  rw [hlm, hblm, kk] at l4
  generalize mul false a2 b2 = p0 at *
  generalize mul false o.1 ob.1 = p1 at *
  generalize mul false o.2.1 ob.2.1 = p2 at *
  generalize mul false h.1 hb.1 = p3 at *
  generalize mul false h.2.1 hb.2.1 = p4 at *
  generalize mul false (fifth k a 0) (b.take k) = p5 at *
  generalize (if (b.drop (2 * k)).length ≤ (fifth k a 4).length then mul false (fifth k a 4) (b.drop (2 * k))
    else mul false (b.drop (2 * k)) (fifth k a 4)) = p6 at *
  simp only [value] at ob1 obm obs
  push_cast at ob1 obm obs
  simp only [Int.add_zero, Int.sub_zero] at ob1 obm obs
  simp only [Int.pow_zero, Int.pow_one, Int.one_mul] at o1 om os h1 hm' hs hb1 hbm hbs
  push_cast at o1 om os h1 hm' hs hb1 hbm hbs
  generalize value (2 ^ 64) (fifth k a 0) = A0 at *
  generalize value (2 ^ 64) (fifth k a 1) = A1 at *
  generalize value (2 ^ 64) (fifth k a 2) = A2 at *
  generalize value (2 ^ 64) (fifth k a 3) = A3 at *
  generalize value (2 ^ 64) (fifth k a 4) = A4 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  refine ⟨?_, l5', l6⟩
  apply holds_seven
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [a2v, b2v]; exact form53_two A0 A1 A2 A3 A4 B0 B1 B2
  · refine ⟨l1, L1, rfl, ?_⟩
    rw [v1]; push_cast; rw [o1, ob1]; exact form53_one A0 A1 A2 A3 A4 B0 B1 B2
  · refine ⟨l2, L2, by split <;> rfl, ?_⟩
    rw [v2]; push_cast; rw [om, obm, abs_mul_abs, os, obs]
    by_cases hc : (decide (((A4 : Int) + A2 + A0) - (A3 + A1) < 0) != decide ((B0 : Int) - B1 + B2 < 0)) = true
    · simp only [hc, ite_true]; exact (form53_minusOne A0 A1 A2 A3 A4 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form53_minusOne A0 A1 A2 A3 A4 B0 B1 B2).1
  · refine ⟨l3, L3, rfl, ?_⟩
    rw [v3]; push_cast; rw [h1, hb1]; exact form53_half A0 A1 A2 A3 A4 B0 B1 B2
  · refine ⟨l4, L4, by split <;> rfl, ?_⟩
    rw [v4]; push_cast; rw [hm', hbm, abs_mul_abs, hs, hbs]
    by_cases hc : (decide ((16 * (A0 : Int) + 4 * A2 + A4) - 2 * (4 * A1 + A3) < 0) != decide ((4 * (B0 : Int) + B2) - 2 * B1 < 0)) = true
    · simp only [hc, ite_true]; exact (form53_minusHalf A0 A1 A2 A3 A4 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form53_minusHalf A0 A1 A2 A3 A4 B0 B1 B2).1
  · refine ⟨l5'', L5, rfl, ?_⟩
    rw [v5]; exact (form53_ends A0 A1 A2 A3 A4 B0 B1 B2).1
  · refine ⟨l6', L6, rfl, ?_⟩
    rw [v6]; exact (form53_ends A0 A1 A2 A3 A4 B0 B1 B2).2

/-- The coefficients of the product of a number's fifths and another one's thirds are below three times the square of `β^k`. -/
theorem coeffs53_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 5 * k) (kb : b.length ≤ 3 * k) :
    ∀ x ∈ coeffs53 (2 ^ 64) k a b, x < 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have pl : ∀ i, value (2 ^ 64) (fifth k a i) < (2 ^ 64) ^ k := by
    intro i
    apply part_lt
    · simp only [fifth]; split
      · exact (ha.drop _).take _
      · exact ha.drop _
    · simp only [fifth]; split
      · simp only [List.length_take]; exact Nat.min_le_left _ _
      · simp; omega
  have a0 := pl 0; have a1 := pl 1; have a2 := pl 2; have a3 := pl 3; have a4 := pl 4
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) ((hb.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b2 := part_lt (k := k) (hb.drop (2 * k)) (by simp only [List.length_drop]; omega)
  clear pl
  simp only [coeffs53]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (fifth k a 0) = A0 at *
  generalize value (2 ^ 64) (fifth k a 1) = A1 at *
  generalize value (2 ^ 64) (fifth k a 2) = A2 at *
  generalize value (2 ^ 64) (fifth k a 3) = A3 at *
  generalize value (2 ^ 64) (fifth k a 4) = A4 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0; have := m a1 b2
  have := m a2 b1; have := m a3 b0; have := m a2 b2; have := m a3 b1; have := m a4 b0; have := m a3 b2; have := m a4 b1; have := m a4 b2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The five parts of a number of Toom-5/3, as numbers. -/
theorem fifthsOf {β : Nat} {a : List Nat} {k : Nat} (hk : 4 * k ≤ a.length) :
    value β a = value β (fifth k a 0) + β ^ k * value β (fifth k a 1) + β ^ (2 * k) * value β (fifth k a 2) + β ^ (3 * k) * value β (fifth k a 3)
      + β ^ (4 * k) * value β (fifth k a 4) := by
  have c : ∀ i, i < 4 → value β (a.drop (i * k)) = value β (fifth k a i) + β ^ k * value β (a.drop ((i + 1) * k)) := by
    intro i hi
    have t := value_take_drop (β := β) (a.drop (i * k)) k
    rw [List.drop_drop, show i * k + k = (i + 1) * k by grind] at t
    have l : ((a.drop (i * k)).take k).length = k := by simp; have : (i + 1) * k ≤ 4 * k := Nat.mul_le_mul_right _ (by omega); grind
    rw [l] at t
    simpa [fifth, hi] using t
  have c0 := c 0 (by omega)
  have c1 := c 1 (by omega)
  have c2 := c 2 (by omega)
  have c3 := c 3 (by omega)
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add, Nat.one_mul] at c0 c1 c2 c3
  have e4 : fifth k a 4 = a.drop (4 * k) := by simp [fifth]
  rw [e4]
  rw [show (1 + 1) * k = 2 * k by omega] at c1 c2
  rw [show (2 + 1) * k = 3 * k by omega] at c2 c3
  rw [show (3 + 1) * k = 4 * k by omega] at c3
  have q : ∀ j, β ^ (j * k) = (β ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [c0, c1, c2, c3, q 2, q 3, q 4]
  generalize β ^ k = K
  grind

/-- The product of a number in fifths and one in thirds by the coefficients. -/
theorem coeffs53_sum {β k : Nat} {a b : List Nat} (ka : 4 * k ≤ a.length) (kb : 2 * k ≤ b.length) :
    (coeffs53 β k a b).getD 0 0 + β ^ k * (coeffs53 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs53 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs53 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs53 β k a b).getD 4 0 + (β ^ k) ^ 5 * (coeffs53 β k a b).getD 5 0
      + (β ^ k) ^ 6 * (coeffs53 β k a b).getD 6 0 = value β a * value β b := by
  have q : ∀ j, β ^ (j * k) = (β ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  have p2 : β ^ (2 * k) = (β ^ k) ^ 2 := q 2
  rw [fifthsOf ka, thirds kb, q 2, q 3, q 4]
  show _ = _
  simp only [coeffs53, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (fifth k a 0) = A0
  generalize value β (fifth k a 1) = A1
  generalize value β (fifth k a 2) = A2
  generalize value β (fifth k a 3) = A3
  generalize value β (fifth k a 4) = A4
  generalize value β (b.take k) = B0
  generalize value β ((b.drop k).take k) = B1
  generalize value β (b.drop (2 * k)) = B2
  grind

/-- **`toom53` is the product,** for a number of more than four fifths `k` and at most five, and one of more than `2k` limbs and at most `3k`. -/
theorem toom53_right : Gives53 (2 ^ 64) (toom53 64) := by
  intro mul a b hm ha hb big m2 m3
  simp only [toom53]
  generalize hk : (a.length + 4) / 5 = k at hm big m2 m3 ⊢
  have k5 : a.length ≤ 5 * k := by omega
  have bnd := coeffs53_lt (k := k) ha hb k5 m3
  obtain ⟨H, l5, l6⟩ := toom53Products_right hm ha hb big k5 m2 m3
  have F := exec_right (by decide) (by decide) bnd (room43 k)
    (toom4Steps (toom53Products 64 mul k a b).2.1 (toom53Products 64 mul k a b).2.2) H (toom4Steps_right _ _)
  generalize toom53Products 64 mul k a b = P at H F l5 l6 ⊢
  generalize exec 64 P.1 (toom4Steps P.2.1 P.2.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, hP⟩ := seven (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, hV⟩ := seven (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l5 l6 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4, v5, v6].take 5 ++ [p0, p1, p2, p3, p4, p5, p6].drop 5 = [v0, v1, v2, v3, v4, p5, p6] := rfl
  rw [ev]
  have cap : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room43 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 7) : (coeffs53 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs53 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs53]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 5) (by decide)) (by simp [coeffs53, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 4) (by decide)) (by simp [coeffs53, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 3) (by decide)) (by simp [coeffs53, Form.eval])
  obtain ⟨o3, ol3, oL3⟩ := F.out (i := 3) (by decide) (below (i := 2) (by decide)) (by simp [coeffs53, Form.eval])
  obtain ⟨o4, ol4, oL4⟩ := F.out (i := 4) (by decide) (below (i := 1) (by decide)) (by simp [coeffs53, Form.eval])
  obtain ⟨_, r5⟩ := H.read 5 (by decide) (by simp)
  obtain ⟨_, r6⟩ := H.read 6 (by decide) (by simp)
  have L5 := H.limbs 5 (by simp)
  have L6 := H.limbs 6 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 o3 ol3 oL3 o4 ol4 oL4 r5 r6 L5 L6 l5 l6
  have v5' : value (2 ^ 64) p5 = (coeffs53 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom4Forms P.2.1 P.2.2).getD 5 []).eval (coeffs53 (2 ^ 64) k a b) = (((coeffs53 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom4Forms, coeffs53, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r5; exact_mod_cast r5
  have v6' : value (2 ^ 64) p6 = (coeffs53 (2 ^ 64) k a b).getD 6 0 := by
    have e : ((toom4Forms P.2.1 P.2.2).getD 6 []).eval (coeffs53 (2 ^ 64) k a b) = (((coeffs53 (2 ^ 64) k a b).getD 6 0 : Nat) : Int) := by
      simp only [toom4Forms, coeffs53, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r6; exact_mod_cast r6
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose4_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, v3, v4, p5, p6]) (by decide)
    (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨ol3, oL3, o3⟩ ⟨ol4, oL4, o4⟩ ⟨l5, L5, v5'⟩ ⟨l6, L6, v6'⟩
  have t := coeffs53_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs53 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs53 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs53 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs53 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs53 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (coeffs53 (2 ^ 64) k a b).getD 5 0 = C5 at cv t
    generalize (coeffs53 (2 ^ 64) k a b).getD 6 0 = C6 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose4 64 k [v0, v1, v2, v3, v4, p5, p6]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 + K ^ 5 * C5 + K ^ 6 * C6 : Nat) : Int) = ((VA * VB : Nat) : Int) := by rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-! ## Toom-6/3 and Toom-5/4: products of eight coefficients, by their values at 0, ∞, ±1, ±2 and ±1/2 -/

/-- `interpolate8`'s steps on the products at 1, −1, 2, −2, 1/2 and −1/2 (numbers 0 to 5; the last two times 2^7) and those at 0 and ∞ (6 and 7), for the
signs of the values at −1, −2 and −1/2: `c2`, `c1`, `c6`, `c5`, `c4`, `c3` come out in 0 to 5. Each pair gives the even part's value and the odd part's;
then the even coefficients and the odd ones each by the same seven steps. -/
def toom8Steps (below1 below2 belowh : Bool) : List Step :=
  [if below1 then .add 1 0 else .comb 1 0 0 0 .less, .exact 1 1 1, .sub 0 1,
    if below2 then .add 3 2 else .comb 3 2 0 0 .less, .exact 3 2 1, .comb 2 3 0 1 .minus,
    if belowh then .add 5 4 else .comb 5 4 0 0 .less, .exact 5 1 1, .sub 4 5,
    .sub 0 6, .sub 2 6, .exact 2 2 1, .comb 4 6 0 7 .minus, .exact 4 1 1,
    .sub 1 7, .comb 3 7 0 6 .minus, .sub 5 7, .exact 5 2 1,
    .sub 2 0, .exact 2 0 3, .comb 4 0 0 4 .less, .exact 4 0 3, .sub 4 2, .exact 4 0 3, .sub 2 4, .exact 2 0 5, .sub 0 4, .sub 0 2,
    .sub 3 1, .exact 3 0 3, .comb 5 1 0 4 .less, .exact 5 0 3, .sub 5 3, .exact 5 0 3, .sub 3 5, .exact 3 0 5, .sub 1 5, .sub 1 3]

/-- The values of a product of eight coefficients at 1, −1 (or its negation), 2, −2 (or its negation), 1/2 and −1/2 (both times 2^7, the second or its
negation), and at 0 and ∞, as forms in its coefficients `c0, …, c7`. -/
def toom8Forms (below1 below2 belowh : Bool) : List Form :=
  [[1, 1, 1, 1, 1, 1, 1, 1], if below1 then [-1, 1, -1, 1, -1, 1, -1, 1] else [1, -1, 1, -1, 1, -1, 1, -1],
    [1, 2, 4, 8, 16, 32, 64, 128], if below2 then [-1, 2, -4, 8, -16, 32, -64, 128] else [1, -2, 4, -8, 16, -32, 64, -128],
    [128, 64, 32, 16, 8, 4, 2, 1], if belowh then [-128, 64, -32, 16, -8, 4, -2, 1] else [128, -64, 32, -16, 8, -4, 2, -1],
    [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1]]

/-- `interpolate8`'s steps give the coefficients, whatever the signs of the values at −1, −2 and −1/2. -/
theorem toom8Steps_right (below1 below2 belowh : Bool) :
    run 64 6 (2 ^ 128 / 4) (toom8Forms below1 below2 belowh) (toom8Steps below1 below2 belowh)
      = some [[0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0],
          [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  cases below1 <;> cases below2 <;> cases belowh <;> decide

/-- What's said of eight numbers, six working ones and two read, given what's said of each. -/
theorem holds_eight {w L : Nat} {c : List Nat} {p0 p1 p2 p3 p4 p5 p6 p7 : List Nat} {f0 f1 f2 f3 f4 f5 f6 f7 : Form}
    (h0 : p0.length = L ∧ Limbs (2 ^ w) p0 ∧ f0.length = c.length ∧ (value (2 ^ w) p0 : Int) = f0.eval c)
    (h1 : p1.length = L ∧ Limbs (2 ^ w) p1 ∧ f1.length = c.length ∧ (value (2 ^ w) p1 : Int) = f1.eval c)
    (h2 : p2.length = L ∧ Limbs (2 ^ w) p2 ∧ f2.length = c.length ∧ (value (2 ^ w) p2 : Int) = f2.eval c)
    (h3 : p3.length = L ∧ Limbs (2 ^ w) p3 ∧ f3.length = c.length ∧ (value (2 ^ w) p3 : Int) = f3.eval c)
    (h4 : p4.length = L ∧ Limbs (2 ^ w) p4 ∧ f4.length = c.length ∧ (value (2 ^ w) p4 : Int) = f4.eval c)
    (h5 : p5.length = L ∧ Limbs (2 ^ w) p5 ∧ f5.length = c.length ∧ (value (2 ^ w) p5 : Int) = f5.eval c)
    (h6 : p6.length ≤ L ∧ Limbs (2 ^ w) p6 ∧ f6.length = c.length ∧ (value (2 ^ w) p6 : Int) = f6.eval c)
    (h7 : p7.length ≤ L ∧ Limbs (2 ^ w) p7 ∧ f7.length = c.length ∧ (value (2 ^ w) p7 : Int) = f7.eval c) :
    Holds w 6 L c [p0, p1, p2, p3, p4, p5, p6, p7] [f0, f1, f2, f3, f4, f5, f6, f7] := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
    · exact h4.2.2.1
    · exact h5.2.2.1
    · exact h6.2.2.1
    · exact h7.2.2.1
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
    · exact h5.2.1
    · exact h6.2.1
    · exact h7.2.1
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0.1, 0, by show (value (2 ^ w) p0 : Int) = f0.eval c + 0 * _; rw [h0.2.2.2]; simp⟩
    · exact ⟨h1.1, 0, by show (value (2 ^ w) p1 : Int) = f1.eval c + 0 * _; rw [h1.2.2.2]; simp⟩
    · exact ⟨h2.1, 0, by show (value (2 ^ w) p2 : Int) = f2.eval c + 0 * _; rw [h2.2.2.2]; simp⟩
    · exact ⟨h3.1, 0, by show (value (2 ^ w) p3 : Int) = f3.eval c + 0 * _; rw [h3.2.2.2]; simp⟩
    · exact ⟨h4.1, 0, by show (value (2 ^ w) p4 : Int) = f4.eval c + 0 * _; rw [h4.2.2.2]; simp⟩
    · exact ⟨h5.1, 0, by show (value (2 ^ w) p5 : Int) = f5.eval c + 0 * _; rw [h5.2.2.2]; simp⟩
  · intro i hi hb
    simp only [List.length_cons, List.length_nil] at hb
    rcases (by omega : i = 6 ∨ i = 7) with rfl | rfl
    · exact ⟨h6.1, h6.2.2.2⟩
    · exact ⟨h7.1, h7.2.2.2⟩

/-- `interpolate8`'s last lines: the products at 0 and ∞ where they go with `5k` zeros between them, then `c1` to `c6` added. -/
def recompose8 (w k : Nat) (v : List (List Nat)) : List Nat :=
  let r := v.getD 6 [] ++ List.replicate (5 * k) 0 ++ v.getD 7 []
  addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) (addAt (2 ^ w) r k (v.getD 1 [])) (2 * k) (v.getD 0 [])) (3 * k)
    (v.getD 5 [])) (4 * k) (v.getD 4 [])) (5 * k) (v.getD 3 [])) (6 * k) (v.getD 2 [])

/-- **`interpolate8`'s last lines give the product** from its coefficients, modulo `β^N`. -/
theorem recompose8_right {w k N : Nat} (hw : 0 < w) {v : List (List Nat)} {C0 C1 C2 C3 C4 C5 C6 C7 : Nat} (hN : 7 * k ≤ N)
    (e0 : (v.getD 0 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 0 []) ∧ value (2 ^ w) (v.getD 0 []) = C2)
    (e1 : (v.getD 1 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 1 []) ∧ value (2 ^ w) (v.getD 1 []) = C1)
    (e2 : (v.getD 2 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 2 []) ∧ value (2 ^ w) (v.getD 2 []) = C6)
    (e3 : (v.getD 3 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 3 []) ∧ value (2 ^ w) (v.getD 3 []) = C5)
    (e4 : (v.getD 4 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 4 []) ∧ value (2 ^ w) (v.getD 4 []) = C4)
    (e5 : (v.getD 5 []).length = 2 * k + 2 ∧ Limbs (2 ^ w) (v.getD 5 []) ∧ value (2 ^ w) (v.getD 5 []) = C3)
    (e6 : (v.getD 6 []).length = 2 * k ∧ Limbs (2 ^ w) (v.getD 6 []) ∧ value (2 ^ w) (v.getD 6 []) = C0)
    (e7 : (v.getD 7 []).length = N - 7 * k ∧ Limbs (2 ^ w) (v.getD 7 []) ∧ value (2 ^ w) (v.getD 7 []) = C7) :
    (∃ c : Int, (value (2 ^ w) (recompose8 w k v) : Int)
        = C0 + ((2 ^ w) ^ k : Nat) * C1 + ((2 ^ w) ^ k : Nat) ^ 2 * C2 + ((2 ^ w) ^ k : Nat) ^ 3 * C3 + ((2 ^ w) ^ k : Nat) ^ 4 * C4
          + ((2 ^ w) ^ k : Nat) ^ 5 * C5 + ((2 ^ w) ^ k : Nat) ^ 6 * C6 + ((2 ^ w) ^ k : Nat) ^ 7 * C7 + c * ((2 ^ w) ^ N : Nat))
      ∧ (recompose8 w k v).length = N ∧ Limbs (2 ^ w) (recompose8 w k v) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [recompose8]
  generalize v.getD 0 [] = u0 at *
  generalize v.getD 1 [] = u1 at *
  generalize v.getD 2 [] = u2 at *
  generalize v.getD 3 [] = u3 at *
  generalize v.getD 4 [] = u4 at *
  generalize v.getD 5 [] = u5 at *
  generalize v.getD 6 [] = u6 at *
  generalize v.getD 7 [] = u7 at *
  obtain ⟨l0, L0, v0⟩ := e0
  obtain ⟨l1, L1, v1⟩ := e1
  obtain ⟨l2, L2, v2⟩ := e2
  obtain ⟨l3, L3, v3⟩ := e3
  obtain ⟨l4, L4, v4⟩ := e4
  obtain ⟨l5, L5, v5⟩ := e5
  obtain ⟨l6, L6, v6⟩ := e6
  obtain ⟨l7, L7, v7⟩ := e7
  have rl : (u6 ++ List.replicate (5 * k) 0 ++ u7).length = N := by simp only [List.length_append, List.length_replicate, l6, l7]; omega
  have rL : Limbs (2 ^ w) (u6 ++ List.replicate (5 * k) 0 ++ u7) := Limbs.append.2 ⟨Limbs.append.2 ⟨L6, Limbs.zeros (by omega) _⟩, L7⟩
  have rv : value (2 ^ w) (u6 ++ List.replicate (5 * k) 0 ++ u7) = value (2 ^ w) u6 + (2 ^ w) ^ (7 * k) * value (2 ^ w) u7 := by
    rw [value_append, value_append, value_zeros]
    simp only [List.length_append, List.length_replicate, l6]
    rw [show 2 * k + 5 * k = 7 * k by omega]; omega
  generalize u6 ++ List.replicate (5 * k) 0 ++ u7 = r at *
  obtain ⟨⟨c1, a1⟩, al1, aL1⟩ := addAt_mod h1 rL L1 (by omega : k ≤ r.length)
  generalize addAt (2 ^ w) r k u1 = r1 at *
  obtain ⟨⟨c2, a2⟩, al2, aL2⟩ := addAt_mod h1 aL1 L0 (by omega : 2 * k ≤ r1.length)
  generalize addAt (2 ^ w) r1 (2 * k) u0 = r2 at *
  obtain ⟨⟨c3, a3⟩, al3, aL3⟩ := addAt_mod h1 aL2 L5 (by omega : 3 * k ≤ r2.length)
  generalize addAt (2 ^ w) r2 (3 * k) u5 = r3 at *
  obtain ⟨⟨c4, a4⟩, al4, aL4⟩ := addAt_mod h1 aL3 L4 (by omega : 4 * k ≤ r3.length)
  generalize addAt (2 ^ w) r3 (4 * k) u4 = r4 at *
  obtain ⟨⟨c5, a5⟩, al5, aL5⟩ := addAt_mod h1 aL4 L3 (by omega : 5 * k ≤ r4.length)
  generalize addAt (2 ^ w) r4 (5 * k) u3 = r5 at *
  obtain ⟨⟨c6, a6⟩, al6, aL6⟩ := addAt_mod h1 aL5 L2 (by omega : 6 * k ≤ r5.length)
  refine ⟨⟨c1 + c2 + c3 + c4 + c5 + c6, ?_⟩, by omega, aL6⟩
  rw [al5, al4, al3, al2, al1, rl] at a6
  rw [al4, al3, al2, al1, rl] at a5
  rw [al3, al2, al1, rl] at a4
  rw [al2, al1, rl] at a3
  rw [al1, rl] at a2
  rw [rl] at a1
  have pw : ∀ j, (2 ^ w) ^ (j * k) = ((2 ^ w) ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [pw 7] at rv
  rw [pw 2] at a2
  rw [pw 3] at a3
  rw [pw 4] at a4
  rw [pw 5] at a5
  rw [pw 6] at a6
  generalize (2 ^ w) ^ k = K at *
  generalize (2 ^ w) ^ N = P at *
  have rv' : (value (2 ^ w) r : Int) = value (2 ^ w) u6 + (K : Int) ^ 7 * value (2 ^ w) u7 := by exact_mod_cast rv
  push_cast at a1 a2 a3 a4 a5 a6 ⊢
  rw [← v0, ← v1, ← v2, ← v3, ← v4, ← v5, ← v6, ← v7, a6, a5, a4, a3, a2, a1, rv']
  grind

/-- Eight numbers as a list of them. -/
theorem eightOf {α : Type} {l : List α} (h : l.length = 8) : ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

/-- Room for Toom-5/4's exact divisions: coefficients of at most four products. -/
theorem room54 (k : Nat) : 4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) * (2 ^ 128 / 4) ≤ (2 ^ 64) ^ (2 * k + 2) := by
  rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, show ((2 : Nat) ^ 64) ^ 2 = 2 ^ 128 by decide,
    show (2 : Nat) ^ 128 / 4 = 2 ^ 126 by decide]
  generalize (2 ^ 64) ^ k = K
  have h : 4 * 2 ^ 126 ≤ (2 : Nat) ^ 128 := by decide
  have := Nat.mul_le_mul_left (K * K) h
  rw [Nat.mul_comm 4 (K * K), Nat.mul_assoc]
  exact this

/-- `toom63`'s products: at 1, −1, 2, −2, 1/2 and −1/2 (both times 2^7) in `interpolate8`'s order, and those of the lowest parts and of the highest; and
whether the values at −1, −2 and −1/2 of the product are below 0. The longer number's values by the even and the odd parts, as Toom-6's (`at_pair`). -/
def toom63Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (k : Nat) (a b : List Nat) : List (List Nat) × Bool × Bool × Bool :=
  let x := sixth k a
  let b0 := b.take k
  let b1 := (b.drop k).take k
  let b2 := b.drop (2 * k)
  let o := evenOdd w 0 1 0 (horner w 0 k [x 4, x 2, x 0]) (horner w 0 k [x 5, x 3, x 1])
  let ob := atOne w b0 b1 b2 []
  let t := evenOdd w 0 1 1 (horner w 2 k [x 4, x 2, x 0]) (horner w 2 k [x 5, x 3, x 1])
  let tb := evenOdd w 0 1 1 (horner w 2 k [b2, b0]) (horner w 2 k [b1])
  let h := evenOdd w 1 2 0 (horner w 2 k [x 0, x 2, x 4]) (horner w 2 k [x 1, x 3, x 5])
  let hb := evenOdd w 0 1 1 (horner w 2 k [b0, b2]) (horner w 2 k [b1])
  ([mul false o.1 ob.1, mul false o.2.1 ob.2.1, mul false t.1 tb.1, mul false t.2.1 tb.2.1, mul false h.1 hb.1, mul false h.2.1 hb.2.1,
    mul false (x 0) b0, if b2.length ≤ (x 5).length then mul false (x 5) b2 else mul false b2 (x 5)],
    o.2.2 != ob.2.2, t.2.2 != tb.2.2, h.2.2 != hb.2.2)

/-- `toom63`: the products, `interpolate8`'s steps, and the coefficients where they go. -/
def toom63 (w : Nat) : Way := fun mul _ a b =>
  let k := (a.length + 5) / 6
  let p := toom63Products w mul k a b
  let v := exec w p.1 (toom8Steps p.2.1 p.2.2.1 p.2.2.2)
  recompose8 w k (v.take 6 ++ p.1.drop 6)

/-- The coefficients of the product of a number's sixths and another one's thirds. -/
def coeffs63 (β k : Nat) (a b : List Nat) : List Nat :=
  let A := fun i => value β (sixth k a i)
  let b0 := value β (b.take k)
  let b1 := value β ((b.drop k).take k)
  let b2 := value β (b.drop (2 * k))
  [A 0 * b0, A 0 * b1 + A 1 * b0, A 0 * b2 + A 1 * b1 + A 2 * b0, A 1 * b2 + A 2 * b1 + A 3 * b0, A 2 * b2 + A 3 * b1 + A 4 * b0,
    A 3 * b2 + A 4 * b1 + A 5 * b0, A 4 * b2 + A 5 * b1, A 5 * b2]

abbrev cs63 (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) : List Nat :=
  [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A1 * B2 + A2 * B1 + A3 * B0, A2 * B2 + A3 * B1 + A4 * B0, A3 * B2 + A4 * B1 + A5 * B0,
    A4 * B2 + A5 * B1, A5 * B2]

theorem form63_one (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    (((A4 : Int) + A2 + A0) + (A5 + A3 + A1)) * ((B0 : Int) + B1 + B2) = Form.eval [1, 1, 1, 1, 1, 1, 1, 1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form63_minusOne (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    (((A4 : Int) + A2 + A0) - (A5 + A3 + A1)) * ((B0 : Int) - B1 + B2) = Form.eval [1, -1, 1, -1, 1, -1, 1, -1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2)
      ∧ -((((A4 : Int) + A2 + A0) - (A5 + A3 + A1)) * ((B0 : Int) - B1 + B2))
        = Form.eval [-1, 1, -1, 1, -1, 1, -1, 1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form63_two (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    ((16 * (A4 : Int) + 4 * A2 + A0) + 2 * (16 * A5 + 4 * A3 + A1)) * ((4 * (B2 : Int) + B0) + 2 * B1)
      = Form.eval [1, 2, 4, 8, 16, 32, 64, 128] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form63_minusTwo (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    ((16 * (A4 : Int) + 4 * A2 + A0) - 2 * (16 * A5 + 4 * A3 + A1)) * ((4 * (B2 : Int) + B0) - 2 * B1)
        = Form.eval [1, -2, 4, -8, 16, -32, 64, -128] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2)
      ∧ -(((16 * (A4 : Int) + 4 * A2 + A0) - 2 * (16 * A5 + 4 * A3 + A1)) * ((4 * (B2 : Int) + B0) - 2 * B1))
        = Form.eval [-1, 2, -4, 8, -16, 32, -64, 128] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form63_half (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    (2 * (16 * (A0 : Int) + 4 * A2 + A4) + (16 * A1 + 4 * A3 + A5)) * ((4 * (B0 : Int) + B2) + 2 * B1)
      = Form.eval [128, 64, 32, 16, 8, 4, 2, 1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; grind

theorem form63_minusHalf (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    (2 * (16 * (A0 : Int) + 4 * A2 + A4) - (16 * A1 + 4 * A3 + A5)) * ((4 * (B0 : Int) + B2) - 2 * B1)
        = Form.eval [128, -64, 32, -16, 8, -4, 2, -1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2)
      ∧ -((2 * (16 * (A0 : Int) + 4 * A2 + A4) - (16 * A1 + 4 * A3 + A5)) * ((4 * (B0 : Int) + B2) - 2 * B1))
        = Form.eval [-128, 64, -32, 16, -8, 4, -2, 1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form63_ends (A0 A1 A2 A3 A4 A5 B0 B1 B2 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0, 0, 0, 0] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2)
      ∧ ((A5 * B2 : Nat) : Int) = Form.eval [0, 0, 0, 0, 0, 0, 0, 1] (cs63 A0 A1 A2 A3 A4 A5 B0 B1 B2) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- **`toom63`'s products are the values of the forms** that `interpolate8`'s steps start from, at the coefficients of the product. -/
theorem toom63Products_right {mul : Bool → List Nat → List Nat → List Nat} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (k5 : 5 * k < a.length) (k6 : a.length ≤ 6 * k) (m2 : 2 * k < b.length) (m3 : b.length ≤ 3 * k) :
    let P := toom63Products 64 mul k a b
    Holds 64 6 (2 * k + 2) (coeffs63 (2 ^ 64) k a b) P.1 (toom8Forms P.2.1 P.2.2.1 P.2.2.2)
      ∧ (P.1.getD 6 []).length = 2 * k ∧ (P.1.getD 7 []).length = a.length + b.length - 7 * k := by
  have no : false = true → ∀ x y : List Nat, x = y := fun h => by cases h
  have xL : ∀ i, Limbs (2 ^ 64) (sixth k a i) := by
    intro i; simp only [sixth]; split
    · exact (ha.drop _).take _
    · exact ha.drop _
  have xl : ∀ i, (sixth k a i).length ≤ k := by
    intro i; simp only [sixth]; split
    · simp only [List.length_take]; exact Nat.min_le_left _ _
    · simp; omega
  have x0l : (sixth k a 0).length = k := by simp [sixth]; omega
  have x5l : (sixth k a 5).length = a.length - 5 * k := by simp [sixth]
  have pb0 : (b.take k).length = k := by simp; omega
  have r1 : ((b.drop k).take k).length = k := by simp; omega
  have r2 : (b.drop (2 * k)).length ≤ k := by simp; omega
  have pb2 : (b.drop (2 * k)).length = b.length - 2 * k := by simp
  obtain ⟨v6, l6, L6⟩ := hm false (sixth k a 0) (b.take k) (fun h => no h _ _) (xL 0) (hb.take k) (by omega) (by omega)
  have c7 : let q := if (b.drop (2 * k)).length ≤ (sixth k a 5).length then mul false (sixth k a 5) (b.drop (2 * k))
        else mul false (b.drop (2 * k)) (sixth k a 5)
      value (2 ^ 64) q = value (2 ^ 64) (sixth k a 5) * value (2 ^ 64) (b.drop (2 * k)) ∧ q.length = a.length + b.length - 7 * k
        ∧ Limbs (2 ^ 64) q := by
    intro q
    simp only [q]
    split
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (xL 5) (hb.drop (2 * k)) c (by omega)
      exact ⟨v, by rw [l]; omega, L⟩
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (hb.drop (2 * k)) (xL 5) (by omega) (by omega)
      exact ⟨by rw [v, Nat.mul_comm], by rw [l]; omega, L⟩
  have l6' : (mul false (sixth k a 0) (b.take k)).length = 2 * k := by rw [l6, x0l, pb0]; omega
  have l6'' : (mul false (sixth k a 0) (b.take k)).length ≤ 2 * k + 2 := by rw [l6']; omega
  obtain ⟨v7, l7, L7⟩ := c7
  have l7' : (if (b.drop (2 * k)).length ≤ (sixth k a 5).length then mul false (sixth k a 5) (b.drop (2 * k))
      else mul false (b.drop (2 * k)) (sixth k a 5)).length ≤ 2 * k + 2 := by rw [l7]; omega
  clear l6 pb2
  have bK := fun {x : List Nat} (hx : Limbs (2 ^ 64) x) (lx : x.length ≤ k) => part_lt (k := k) hx lx
  have bA := fun i => bK (xL i) (xl i)
  have bA0 := bA 0; have bA1 := bA 1; have bA2 := bA 2; have bA3 := bA 3; have bA4 := bA 4; have bA5 := bA 5
  have bB0 := bK (hb.take k) (by omega); have bB1 := bK ((hb.drop k).take k) (by omega); have bB2 := bK (hb.drop (2 * k)) r2
  have hN : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have xb := atOne_right (w := 64) (k := k) (by omega) (hb.take k) ((hb.drop k).take k) (hb.drop (2 * k)) (Limbs.nil) pb0 r1 r2 (by simp)
  have ps : ∀ (l : List (List Nat)), (∀ x ∈ l, Limbs (2 ^ 64) x ∧ x.length ≤ k) → ∀ x ∈ l, Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 :=
    fun l h x hx => ⟨(h x hx).1, by have := (h x hx).2; omega⟩
  have mem2 : ∀ (p q : List Nat), Limbs (2 ^ 64) p → p.length ≤ k → Limbs (2 ^ 64) q → q.length ≤ k →
      ∀ x ∈ [p, q], Limbs (2 ^ 64) x ∧ x.length ≤ k := by
    intro p q Lp lp Lq lq x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨Lp, lp⟩
    · exact ⟨Lq, lq⟩
  have mem1 : ∀ (p : List Nat), Limbs (2 ^ 64) p → p.length ≤ k → ∀ x ∈ [p], Limbs (2 ^ 64) x ∧ x.length ≤ k := by
    intro p Lp lp x hx; simp at hx; subst hx; exact ⟨Lp, lp⟩
  have none : ∀ x ∈ ([] : List (List Nat)), Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 := by intro x hx; simp at hx
  generalize hK : (2 ^ 64) ^ k = KK at *
  have big : 65536 * KK ≤ 2 ^ 64 * KK := Nat.mul_le_mul_right _ (by decide)
  have x1 := evenOddOf_right (w := 64) (k := k) (S := 0) (A := 0) (B := 0) (by omega) (by omega) (by omega) (xL 4) (xl 4) (xL 5) (xl 5)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 0) (xl 0))) (ps _ (mem2 _ _ (xL 3) (xl 3) (xL 1) (xl 1)))
    (E := value (2 ^ 64) (sixth k a 4) + value (2 ^ 64) (sixth k a 2) + value (2 ^ 64) (sixth k a 0))
    (O := value (2 ^ 64) (sixth k a 5) + value (2 ^ 64) (sixth k a 3) + value (2 ^ 64) (sixth k a 1))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero]; omega)
  have x2 := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (xL 4) (xl 4) (xL 5) (xl 5)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 0) (xl 0))) (ps _ (mem2 _ _ (xL 3) (xl 3) (xL 1) (xl 1)))
    (E := 16 * value (2 ^ 64) (sixth k a 4) + 4 * value (2 ^ 64) (sixth k a 2) + value (2 ^ 64) (sixth k a 0))
    (O := 16 * value (2 ^ 64) (sixth k a 5) + 4 * value (2 ^ 64) (sixth k a 3) + value (2 ^ 64) (sixth k a 1))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have xh := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 1) (B := 0) (by omega) (by omega) (by omega) (xL 0) (xl 0) (xL 1) (xl 1)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 4) (xl 4))) (ps _ (mem2 _ _ (xL 3) (xl 3) (xL 5) (xl 5)))
    (E := 16 * value (2 ^ 64) (sixth k a 0) + 4 * value (2 ^ 64) (sixth k a 2) + value (2 ^ 64) (sixth k a 4))
    (O := 16 * value (2 ^ 64) (sixth k a 1) + 4 * value (2 ^ 64) (sixth k a 3) + value (2 ^ 64) (sixth k a 5))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have y2 := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (hb.drop (2 * k)) r2
    ((hb.drop k).take k) (by omega) (ps _ (mem1 _ (hb.take k) (by omega))) none
    (E := 4 * value (2 ^ 64) (b.drop (2 * k)) + value (2 ^ 64) (b.take k)) (O := value (2 ^ 64) ((b.drop k).take k))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map])
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have yh := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (hb.take k) (by omega)
    ((hb.drop k).take k) (by omega) (ps _ (mem1 _ (hb.drop (2 * k)) r2)) none
    (E := 4 * value (2 ^ 64) (b.take k) + value (2 ^ 64) (b.drop (2 * k))) (O := value (2 ^ 64) ((b.drop k).take k))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map])
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  simp only [toom63Products, coeffs63]
  generalize evenOdd 64 0 (0 + 1) 0 (horner 64 0 k [sixth k a 4, sixth k a 2, sixth k a 0]) (horner 64 0 k [sixth k a 5, sixth k a 3, sixth k a 1]) = o at *
  generalize atOne 64 (b.take k) ((b.drop k).take k) (b.drop (2 * k)) [] = ob at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [sixth k a 4, sixth k a 2, sixth k a 0]) (horner 64 2 k [sixth k a 5, sixth k a 3, sixth k a 1]) = t at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [b.drop (2 * k), b.take k]) (horner 64 2 k [(b.drop k).take k]) = tb at *
  generalize evenOdd 64 1 (1 + 1) 0 (horner 64 2 k [sixth k a 0, sixth k a 2, sixth k a 4]) (horner 64 2 k [sixth k a 1, sixth k a 3, sixth k a 5]) = h at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [b.take k, b.drop (2 * k)]) (horner 64 2 k [(b.drop k).take k]) = hb at *
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := x1
  obtain ⟨ob1, obm, obs, obl1, oblm, obL1, obLm⟩ := xb
  obtain ⟨t1, tm, ts, tl1, tlm, tL1, tLm⟩ := x2
  obtain ⟨tb1, tbm, tbs, tbl1, tblm, tbL1, tbLm⟩ := y2
  obtain ⟨h1, hm', hs, hl1, hlm, hL1, hLm⟩ := xh
  obtain ⟨hb1, hbm, hbs, hbl1, hblm, hbL1, hbLm⟩ := yh
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm false o.1 ob.1 (fun h => no h _ _) oL1 obL1 (Nat.le_of_eq (by rw [ol1, obl1])) (Nat.le_of_eq ol1)
  obtain ⟨v1, l1, L1⟩ := hm false o.2.1 ob.2.1 (fun h => no h _ _) oLm obLm (Nat.le_of_eq (by rw [olm, oblm])) (Nat.le_of_eq olm)
  obtain ⟨v2, l2, L2⟩ := hm false t.1 tb.1 (fun h => no h _ _) tL1 tbL1 (Nat.le_of_eq (by rw [tl1, tbl1])) (Nat.le_of_eq tl1)
  obtain ⟨v3, l3, L3⟩ := hm false t.2.1 tb.2.1 (fun h => no h _ _) tLm tbLm (Nat.le_of_eq (by rw [tlm, tblm])) (Nat.le_of_eq tlm)
  obtain ⟨v4, l4, L4⟩ := hm false h.1 hb.1 (fun h => no h _ _) hL1 hbL1 (Nat.le_of_eq (by rw [hl1, hbl1])) (Nat.le_of_eq hl1)
  obtain ⟨v5, l5, L5⟩ := hm false h.2.1 hb.2.1 (fun h => no h _ _) hLm hbLm (Nat.le_of_eq (by rw [hlm, hblm])) (Nat.le_of_eq hlm)
  rw [ol1, obl1, kk] at l0
  rw [olm, oblm, kk] at l1
  rw [tl1, tbl1, kk] at l2
  rw [tlm, tblm, kk] at l3
  rw [hl1, hbl1, kk] at l4
  rw [hlm, hblm, kk] at l5
  generalize mul false o.1 ob.1 = p0 at *
  generalize mul false o.2.1 ob.2.1 = p1 at *
  generalize mul false t.1 tb.1 = p2 at *
  generalize mul false t.2.1 tb.2.1 = p3 at *
  generalize mul false h.1 hb.1 = p4 at *
  generalize mul false h.2.1 hb.2.1 = p5 at *
  generalize mul false (sixth k a 0) (b.take k) = p6 at *
  generalize (if (b.drop (2 * k)).length ≤ (sixth k a 5).length then mul false (sixth k a 5) (b.drop (2 * k))
    else mul false (b.drop (2 * k)) (sixth k a 5)) = p7 at *
  simp only [value] at ob1 obm obs
  push_cast at ob1 obm obs
  simp only [Int.add_zero, Int.sub_zero] at ob1 obm obs
  simp only [Int.pow_zero, Int.pow_one, Int.one_mul] at o1 om os t1 tm ts tb1 tbm tbs h1 hm' hs hb1 hbm hbs
  push_cast at o1 om os t1 tm ts tb1 tbm tbs h1 hm' hs hb1 hbm hbs
  generalize value (2 ^ 64) (sixth k a 0) = A0 at *
  generalize value (2 ^ 64) (sixth k a 1) = A1 at *
  generalize value (2 ^ 64) (sixth k a 2) = A2 at *
  generalize value (2 ^ 64) (sixth k a 3) = A3 at *
  generalize value (2 ^ 64) (sixth k a 4) = A4 at *
  generalize value (2 ^ 64) (sixth k a 5) = A5 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  refine ⟨?_, l6', l7⟩
  apply holds_eight
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [o1, ob1]; exact form63_one A0 A1 A2 A3 A4 A5 B0 B1 B2
  · refine ⟨l1, L1, by split <;> rfl, ?_⟩
    rw [v1]; push_cast; rw [om, obm, abs_mul_abs, os, obs]
    by_cases hc : (decide (((A4 : Int) + A2 + A0) - (A5 + A3 + A1) < 0) != decide ((B0 : Int) - B1 + B2 < 0)) = true
    · simp only [hc, ite_true]; exact (form63_minusOne A0 A1 A2 A3 A4 A5 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form63_minusOne A0 A1 A2 A3 A4 A5 B0 B1 B2).1
  · refine ⟨l2, L2, rfl, ?_⟩
    rw [v2]; push_cast; rw [t1, tb1]; exact form63_two A0 A1 A2 A3 A4 A5 B0 B1 B2
  · refine ⟨l3, L3, by split <;> rfl, ?_⟩
    rw [v3]; push_cast; rw [tm, tbm, abs_mul_abs, ts, tbs]
    by_cases hc : (decide ((16 * (A4 : Int) + 4 * A2 + A0) - 2 * (16 * A5 + 4 * A3 + A1) < 0) != decide ((4 * (B2 : Int) + B0) - 2 * B1 < 0)) = true
    · simp only [hc, ite_true]; exact (form63_minusTwo A0 A1 A2 A3 A4 A5 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form63_minusTwo A0 A1 A2 A3 A4 A5 B0 B1 B2).1
  · refine ⟨l4, L4, rfl, ?_⟩
    rw [v4]; push_cast; rw [h1, hb1]; exact form63_half A0 A1 A2 A3 A4 A5 B0 B1 B2
  · refine ⟨l5, L5, by split <;> rfl, ?_⟩
    rw [v5]; push_cast; rw [hm', hbm, abs_mul_abs, hs, hbs]
    by_cases hc : (decide (2 * (16 * (A0 : Int) + 4 * A2 + A4) - (16 * A1 + 4 * A3 + A5) < 0) != decide ((4 * (B0 : Int) + B2) - 2 * B1 < 0)) = true
    · simp only [hc, ite_true]; exact (form63_minusHalf A0 A1 A2 A3 A4 A5 B0 B1 B2).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form63_minusHalf A0 A1 A2 A3 A4 A5 B0 B1 B2).1
  · refine ⟨l6'', L6, rfl, ?_⟩
    rw [v6]; exact (form63_ends A0 A1 A2 A3 A4 A5 B0 B1 B2).1
  · refine ⟨l7', L7, rfl, ?_⟩
    rw [v7]; exact (form63_ends A0 A1 A2 A3 A4 A5 B0 B1 B2).2

/-- The coefficients of the product of a number's sixths and another one's thirds are below three times the square of `β^k`. -/
theorem coeffs63_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 6 * k) (kb : b.length ≤ 3 * k) :
    ∀ x ∈ coeffs63 (2 ^ 64) k a b, x < 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have pl : ∀ i, value (2 ^ 64) (sixth k a i) < (2 ^ 64) ^ k := by
    intro i
    apply part_lt
    · simp only [sixth]; split
      · exact (ha.drop _).take _
      · exact ha.drop _
    · simp only [sixth]; split
      · simp only [List.length_take]; exact Nat.min_le_left _ _
      · simp; omega
  have a0 := pl 0; have a1 := pl 1; have a2 := pl 2; have a3 := pl 3; have a4 := pl 4; have a5 := pl 5
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) ((hb.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b2 := part_lt (k := k) (hb.drop (2 * k)) (by simp only [List.length_drop]; omega)
  clear pl
  simp only [coeffs63]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (sixth k a 0) = A0 at *
  generalize value (2 ^ 64) (sixth k a 1) = A1 at *
  generalize value (2 ^ 64) (sixth k a 2) = A2 at *
  generalize value (2 ^ 64) (sixth k a 3) = A3 at *
  generalize value (2 ^ 64) (sixth k a 4) = A4 at *
  generalize value (2 ^ 64) (sixth k a 5) = A5 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) (b.drop (2 * k)) = B2 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0; have := m a1 b2
  have := m a2 b1; have := m a3 b0; have := m a2 b2; have := m a3 b1; have := m a4 b0; have := m a3 b2; have := m a4 b1; have := m a5 b0
  have := m a4 b2; have := m a5 b1; have := m a5 b2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The product of a number in sixths and one in thirds by the coefficients. -/
theorem coeffs63_sum {β k : Nat} {a b : List Nat} (ka : 5 * k ≤ a.length) (kb : 2 * k ≤ b.length) :
    (coeffs63 β k a b).getD 0 0 + β ^ k * (coeffs63 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs63 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs63 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs63 β k a b).getD 4 0 + (β ^ k) ^ 5 * (coeffs63 β k a b).getD 5 0
      + (β ^ k) ^ 6 * (coeffs63 β k a b).getD 6 0 + (β ^ k) ^ 7 * (coeffs63 β k a b).getD 7 0 = value β a * value β b := by
  have q : ∀ j, β ^ (j * k) = (β ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [sixths ka, thirds kb, q 2, q 3, q 4, q 5]
  show _ = _
  simp only [coeffs63, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (sixth k a 0) = A0
  generalize value β (sixth k a 1) = A1
  generalize value β (sixth k a 2) = A2
  generalize value β (sixth k a 3) = A3
  generalize value β (sixth k a 4) = A4
  generalize value β (sixth k a 5) = A5
  generalize value β (b.take k) = B0
  generalize value β ((b.drop k).take k) = B1
  generalize value β (b.drop (2 * k)) = B2
  grind

/-- **`toom63` is the product,** for the shapes that `Gives63` names. -/
theorem toom63_right : Gives63 (2 ^ 64) (toom63 64) := by
  intro mul a b hm ha hb big m2 m3
  simp only [toom63]
  generalize hk : (a.length + 5) / 6 = k at hm big m2 m3 ⊢
  have kn : a.length ≤ 6 * k := by omega
  have bnd := coeffs63_lt (k := k) ha hb kn m3
  obtain ⟨H, l6, l7⟩ := toom63Products_right hm ha hb big kn m2 m3
  have F := exec_right (by decide) (by decide) bnd (room43 k)
    (toom8Steps (toom63Products 64 mul k a b).2.1 (toom63Products 64 mul k a b).2.2.1 (toom63Products 64 mul k a b).2.2.2) H (toom8Steps_right _ _ _)
  generalize toom63Products 64 mul k a b = P at H F l6 l7 ⊢
  generalize exec 64 P.1 (toom8Steps P.2.1 P.2.2.1 P.2.2.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hP⟩ := eightOf (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hV⟩ := eightOf (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l6 l7 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4, v5, v6, v7].take 6 ++ [p0, p1, p2, p3, p4, p5, p6, p7].drop 6 = [v0, v1, v2, v3, v4, v5, p6, p7] := rfl
  rw [ev]
  have cap : 3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room43 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (3 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 8) : (coeffs63 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs63 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs63]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 2) (by decide)) (by simp [coeffs63, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 1) (by decide)) (by simp [coeffs63, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 6) (by decide)) (by simp [coeffs63, Form.eval])
  obtain ⟨o3, ol3, oL3⟩ := F.out (i := 3) (by decide) (below (i := 5) (by decide)) (by simp [coeffs63, Form.eval])
  obtain ⟨o4, ol4, oL4⟩ := F.out (i := 4) (by decide) (below (i := 4) (by decide)) (by simp [coeffs63, Form.eval])
  obtain ⟨o5, ol5, oL5⟩ := F.out (i := 5) (by decide) (below (i := 3) (by decide)) (by simp [coeffs63, Form.eval])
  obtain ⟨_, r6⟩ := H.read 6 (by decide) (by simp)
  obtain ⟨_, r7⟩ := H.read 7 (by decide) (by simp)
  have L6 := H.limbs 6 (by simp)
  have L7 := H.limbs 7 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 o3 ol3 oL3 o4 ol4 oL4 o5 ol5 oL5 r6 r7 L6 L7 l6 l7
  have v6' : value (2 ^ 64) p6 = (coeffs63 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom8Forms P.2.1 P.2.2.1 P.2.2.2).getD 6 []).eval (coeffs63 (2 ^ 64) k a b) = (((coeffs63 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom8Forms, coeffs63, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r6; exact_mod_cast r6
  have v7' : value (2 ^ 64) p7 = (coeffs63 (2 ^ 64) k a b).getD 7 0 := by
    have e : ((toom8Forms P.2.1 P.2.2.1 P.2.2.2).getD 7 []).eval (coeffs63 (2 ^ 64) k a b) = (((coeffs63 (2 ^ 64) k a b).getD 7 0 : Nat) : Int) := by
      simp only [toom8Forms, coeffs63, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r7; exact_mod_cast r7
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose8_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, v3, v4, v5, p6, p7]) (by decide)
    (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨ol3, oL3, o3⟩ ⟨ol4, oL4, o4⟩ ⟨ol5, oL5, o5⟩ ⟨l6, L6, v6'⟩ ⟨l7, L7, v7'⟩
  have t := coeffs63_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs63 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 5 0 = C5 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 6 0 = C6 at cv t
    generalize (coeffs63 (2 ^ 64) k a b).getD 7 0 = C7 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose8 64 k [v0, v1, v2, v3, v4, v5, p6, p7]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 + K ^ 5 * C5 + K ^ 6 * C6 + K ^ 7 * C7 : Nat) : Int) = ((VA * VB : Nat) : Int) := by
      rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-- `toom54`'s products: at 1, −1, 2, −2, 1/2 and −1/2 (both times 2^7) in `interpolate8`'s order, and those of the lowest parts and of the highest; and
whether the values at −1, −2 and −1/2 of the product are below 0. -/
def toom54Products (w : Nat) (mul : Bool → List Nat → List Nat → List Nat) (k : Nat) (a b : List Nat) : List (List Nat) × Bool × Bool × Bool :=
  let x := fifth k a
  let b0 := b.take k
  let b1 := (b.drop k).take k
  let b2 := (b.drop (2 * k)).take k
  let b3 := b.drop (3 * k)
  let o := evenOdd w 0 1 0 (horner w 0 k [x 4, x 2, x 0]) (horner w 0 k [x 3, x 1])
  let ob := atOne w b0 b1 b2 b3
  let t := evenOdd w 0 1 1 (horner w 2 k [x 4, x 2, x 0]) (horner w 2 k [x 3, x 1])
  let tb := evenOdd w 0 1 1 (horner w 2 k [b2, b0]) (horner w 2 k [b3, b1])
  let h := evenOdd w 0 1 1 (horner w 2 k [x 0, x 2, x 4]) (horner w 2 k [x 1, x 3])
  let hb := evenOdd w 1 2 0 (horner w 2 k [b0, b2]) (horner w 2 k [b1, b3])
  ([mul false o.1 ob.1, mul false o.2.1 ob.2.1, mul false t.1 tb.1, mul false t.2.1 tb.2.1, mul false h.1 hb.1, mul false h.2.1 hb.2.1,
    mul false (x 0) b0, if b3.length ≤ (x 4).length then mul false (x 4) b3 else mul false b3 (x 4)],
    o.2.2 != ob.2.2, t.2.2 != tb.2.2, h.2.2 != hb.2.2)

/-- `toom54`: the products, `interpolate8`'s steps, and the coefficients where they go. -/
def toom54 (w : Nat) : Way := fun mul _ a b =>
  let k := (a.length + 4) / 5
  let p := toom54Products w mul k a b
  let v := exec w p.1 (toom8Steps p.2.1 p.2.2.1 p.2.2.2)
  recompose8 w k (v.take 6 ++ p.1.drop 6)

/-- The coefficients of the product of a number's fifths and another one's quarters. -/
def coeffs54 (β k : Nat) (a b : List Nat) : List Nat :=
  let A := fun i => value β (fifth k a i)
  let b0 := value β (b.take k)
  let b1 := value β ((b.drop k).take k)
  let b2 := value β ((b.drop (2 * k)).take k)
  let b3 := value β (b.drop (3 * k))
  [A 0 * b0, A 0 * b1 + A 1 * b0, A 0 * b2 + A 1 * b1 + A 2 * b0, A 0 * b3 + A 1 * b2 + A 2 * b1 + A 3 * b0,
    A 1 * b3 + A 2 * b2 + A 3 * b1 + A 4 * b0, A 2 * b3 + A 3 * b2 + A 4 * b1, A 3 * b3 + A 4 * b2, A 4 * b3]

abbrev cs54 (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) : List Nat :=
  [A0 * B0, A0 * B1 + A1 * B0, A0 * B2 + A1 * B1 + A2 * B0, A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0, A1 * B3 + A2 * B2 + A3 * B1 + A4 * B0,
    A2 * B3 + A3 * B2 + A4 * B1, A3 * B3 + A4 * B2, A4 * B3]

theorem form54_one (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    (((A4 : Int) + A2 + A0) + (A3 + A1)) * ((B0 : Int) + B1 + B2 + B3) = Form.eval [1, 1, 1, 1, 1, 1, 1, 1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; grind

theorem form54_minusOne (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    (((A4 : Int) + A2 + A0) - (A3 + A1)) * ((B0 : Int) - B1 + B2 - B3) = Form.eval [1, -1, 1, -1, 1, -1, 1, -1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3)
      ∧ -((((A4 : Int) + A2 + A0) - (A3 + A1)) * ((B0 : Int) - B1 + B2 - B3))
        = Form.eval [-1, 1, -1, 1, -1, 1, -1, 1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form54_two (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    ((16 * (A4 : Int) + 4 * A2 + A0) + 2 * (4 * A3 + A1)) * ((4 * (B2 : Int) + B0) + 2 * (4 * B3 + B1))
      = Form.eval [1, 2, 4, 8, 16, 32, 64, 128] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; grind

theorem form54_minusTwo (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    ((16 * (A4 : Int) + 4 * A2 + A0) - 2 * (4 * A3 + A1)) * ((4 * (B2 : Int) + B0) - 2 * (4 * B3 + B1))
        = Form.eval [1, -2, 4, -8, 16, -32, 64, -128] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3)
      ∧ -(((16 * (A4 : Int) + 4 * A2 + A0) - 2 * (4 * A3 + A1)) * ((4 * (B2 : Int) + B0) - 2 * (4 * B3 + B1)))
        = Form.eval [-1, 2, -4, 8, -16, 32, -64, 128] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form54_half (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    ((16 * (A0 : Int) + 4 * A2 + A4) + 2 * (4 * A1 + A3)) * (2 * (4 * (B0 : Int) + B2) + (4 * B1 + B3))
      = Form.eval [128, 64, 32, 16, 8, 4, 2, 1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; grind

theorem form54_minusHalf (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    ((16 * (A0 : Int) + 4 * A2 + A4) - 2 * (4 * A1 + A3)) * (2 * (4 * (B0 : Int) + B2) - (4 * B1 + B3))
        = Form.eval [128, -64, 32, -16, 8, -4, 2, -1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3)
      ∧ -(((16 * (A0 : Int) + 4 * A2 + A4) - 2 * (4 * A1 + A3)) * (2 * (4 * (B0 : Int) + B2) - (4 * B1 + B3)))
        = Form.eval [-128, 64, -32, 16, -8, 4, -2, 1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

theorem form54_ends (A0 A1 A2 A3 A4 B0 B1 B2 B3 : Nat) :
    ((A0 * B0 : Nat) : Int) = Form.eval [1, 0, 0, 0, 0, 0, 0, 0] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3)
      ∧ ((A4 * B3 : Nat) : Int) = Form.eval [0, 0, 0, 0, 0, 0, 0, 1] (cs54 A0 A1 A2 A3 A4 B0 B1 B2 B3) := by
  simp only [Form.eval]; push_cast; constructor <;> grind

/-- **`toom54`'s products are the values of the forms** that `interpolate8`'s steps start from, at the coefficients of the product. -/
theorem toom54Products_right {mul : Bool → List Nat → List Nat → List Nat} {k : Nat} {a b : List Nat}
    (hm : MultipliesUpTo (2 ^ 64) mul (k + 1)) (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (k4 : 4 * k < a.length) (k5 : a.length ≤ 5 * k) (m3 : 3 * k < b.length) (m4 : b.length ≤ 4 * k) :
    let P := toom54Products 64 mul k a b
    Holds 64 6 (2 * k + 2) (coeffs54 (2 ^ 64) k a b) P.1 (toom8Forms P.2.1 P.2.2.1 P.2.2.2)
      ∧ (P.1.getD 6 []).length = 2 * k ∧ (P.1.getD 7 []).length = a.length + b.length - 7 * k := by
  have no : false = true → ∀ x y : List Nat, x = y := fun h => by cases h
  have xL : ∀ i, Limbs (2 ^ 64) (fifth k a i) := by
    intro i; simp only [fifth]; split
    · exact (ha.drop _).take _
    · exact ha.drop _
  have xl : ∀ i, (fifth k a i).length ≤ k := by
    intro i; simp only [fifth]; split
    · simp only [List.length_take]; exact Nat.min_le_left _ _
    · simp; omega
  have x0l : (fifth k a 0).length = k := by simp [fifth]; omega
  have x4l : (fifth k a 4).length = a.length - 4 * k := by simp [fifth]
  have pb0 : (b.take k).length = k := by simp; omega
  have r1 : ((b.drop k).take k).length = k := by simp; omega
  have r2 : ((b.drop (2 * k)).take k).length = k := by simp; omega
  have r3 : (b.drop (3 * k)).length ≤ k := by simp; omega
  have pb3 : (b.drop (3 * k)).length = b.length - 3 * k := by simp
  obtain ⟨v6, l6, L6⟩ := hm false (fifth k a 0) (b.take k) (fun h => no h _ _) (xL 0) (hb.take k) (by omega) (by omega)
  have c7 : let q := if (b.drop (3 * k)).length ≤ (fifth k a 4).length then mul false (fifth k a 4) (b.drop (3 * k))
        else mul false (b.drop (3 * k)) (fifth k a 4)
      value (2 ^ 64) q = value (2 ^ 64) (fifth k a 4) * value (2 ^ 64) (b.drop (3 * k)) ∧ q.length = a.length + b.length - 7 * k
        ∧ Limbs (2 ^ 64) q := by
    intro q
    simp only [q]
    split
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (xL 4) (hb.drop (3 * k)) c (by omega)
      exact ⟨v, by rw [l]; omega, L⟩
    · rename_i c
      obtain ⟨v, l, L⟩ := hm false _ _ (fun h => no h _ _) (hb.drop (3 * k)) (xL 4) (by omega) (by omega)
      exact ⟨by rw [v, Nat.mul_comm], by rw [l]; omega, L⟩
  have l6' : (mul false (fifth k a 0) (b.take k)).length = 2 * k := by rw [l6, x0l, pb0]; omega
  have l6'' : (mul false (fifth k a 0) (b.take k)).length ≤ 2 * k + 2 := by rw [l6']; omega
  obtain ⟨v7, l7, L7⟩ := c7
  have l7' : (if (b.drop (3 * k)).length ≤ (fifth k a 4).length then mul false (fifth k a 4) (b.drop (3 * k))
      else mul false (b.drop (3 * k)) (fifth k a 4)).length ≤ 2 * k + 2 := by rw [l7]; omega
  clear l6 pb3
  have bK := fun {x : List Nat} (hx : Limbs (2 ^ 64) x) (lx : x.length ≤ k) => part_lt (k := k) hx lx
  have bA := fun i => bK (xL i) (xl i)
  have bA0 := bA 0; have bA1 := bA 1; have bA2 := bA 2; have bA3 := bA 3; have bA4 := bA 4
  have bB0 := bK (hb.take k) (by omega); have bB1 := bK ((hb.drop k).take k) (by omega)
  have bB2 := bK ((hb.drop (2 * k)).take k) (by omega); have bB3 := bK (hb.drop (3 * k)) r3
  have hN : (2 ^ 64) ^ (k + 1) = 2 ^ 64 * (2 ^ 64) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have xb := atOne_right (w := 64) (k := k) (by omega) (hb.take k) ((hb.drop k).take k) ((hb.drop (2 * k)).take k) (hb.drop (3 * k)) pb0 r1
    (by omega) r3
  have ps : ∀ (l : List (List Nat)), (∀ x ∈ l, Limbs (2 ^ 64) x ∧ x.length ≤ k) → ∀ x ∈ l, Limbs (2 ^ 64) x ∧ x.length ≤ k + 1 :=
    fun l h x hx => ⟨(h x hx).1, by have := (h x hx).2; omega⟩
  have mem2 : ∀ (p q : List Nat), Limbs (2 ^ 64) p → p.length ≤ k → Limbs (2 ^ 64) q → q.length ≤ k →
      ∀ x ∈ [p, q], Limbs (2 ^ 64) x ∧ x.length ≤ k := by
    intro p q Lp lp Lq lq x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨Lp, lp⟩
    · exact ⟨Lq, lq⟩
  have mem1 : ∀ (p : List Nat), Limbs (2 ^ 64) p → p.length ≤ k → ∀ x ∈ [p], Limbs (2 ^ 64) x ∧ x.length ≤ k := by
    intro p Lp lp x hx; simp at hx; subst hx; exact ⟨Lp, lp⟩
  generalize hK : (2 ^ 64) ^ k = KK at *
  have big : 65536 * KK ≤ 2 ^ 64 * KK := Nat.mul_le_mul_right _ (by decide)
  have x1 := evenOddOf_right (w := 64) (k := k) (S := 0) (A := 0) (B := 0) (by omega) (by omega) (by omega) (xL 4) (xl 4) (xL 3) (xl 3)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 0) (xl 0))) (ps _ (mem1 _ (xL 1) (xl 1)))
    (E := value (2 ^ 64) (fifth k a 4) + value (2 ^ 64) (fifth k a 2) + value (2 ^ 64) (fifth k a 0))
    (O := value (2 ^ 64) (fifth k a 3) + value (2 ^ 64) (fifth k a 1))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero]; omega)
  have x2 := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (xL 4) (xl 4) (xL 3) (xl 3)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 0) (xl 0))) (ps _ (mem1 _ (xL 1) (xl 1)))
    (E := 16 * value (2 ^ 64) (fifth k a 4) + 4 * value (2 ^ 64) (fifth k a 2) + value (2 ^ 64) (fifth k a 0))
    (O := 4 * value (2 ^ 64) (fifth k a 3) + value (2 ^ 64) (fifth k a 1))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have xh := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) (xL 0) (xl 0) (xL 1) (xl 1)
    (ps _ (mem2 _ _ (xL 2) (xl 2) (xL 4) (xl 4))) (ps _ (mem1 _ (xL 3) (xl 3)))
    (E := 16 * value (2 ^ 64) (fifth k a 0) + 4 * value (2 ^ 64) (fifth k a 2) + value (2 ^ 64) (fifth k a 4))
    (O := 4 * value (2 ^ 64) (fifth k a 1) + value (2 ^ 64) (fifth k a 3))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have y2 := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 0) (B := 1) (by omega) (by omega) (by omega) ((hb.drop (2 * k)).take k)
    (by omega) (hb.drop (3 * k)) r3 (ps _ (mem1 _ (hb.take k) (by omega))) (ps _ (mem1 _ ((hb.drop k).take k) (by omega)))
    (E := 4 * value (2 ^ 64) ((b.drop (2 * k)).take k) + value (2 ^ 64) (b.take k))
    (O := 4 * value (2 ^ 64) (b.drop (3 * k)) + value (2 ^ 64) ((b.drop k).take k))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  have yh := evenOddOf_right (w := 64) (k := k) (S := 2) (A := 1) (B := 0) (by omega) (by omega) (by omega) (hb.take k) (by omega)
    ((hb.drop k).take k) (by omega) (ps _ (mem1 _ ((hb.drop (2 * k)).take k) (by omega))) (ps _ (mem1 _ (hb.drop (3 * k)) r3))
    (E := 4 * value (2 ^ 64) (b.take k) + value (2 ^ 64) ((b.drop (2 * k)).take k))
    (O := 4 * value (2 ^ 64) ((b.drop k).take k) + value (2 ^ 64) (b.drop (3 * k)))
    (by simp only [hornerSum, List.map]; push_cast; omega) (by simp only [hornerSum, List.map]; push_cast; omega)
    (by rw [hN]; simp only [Nat.pow_zero, Nat.pow_one]; omega)
  simp only [toom54Products, coeffs54]
  generalize evenOdd 64 0 (0 + 1) 0 (horner 64 0 k [fifth k a 4, fifth k a 2, fifth k a 0]) (horner 64 0 k [fifth k a 3, fifth k a 1]) = o at *
  generalize atOne 64 (b.take k) ((b.drop k).take k) ((b.drop (2 * k)).take k) (b.drop (3 * k)) = ob at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [fifth k a 4, fifth k a 2, fifth k a 0]) (horner 64 2 k [fifth k a 3, fifth k a 1]) = t at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [(b.drop (2 * k)).take k, b.take k]) (horner 64 2 k [b.drop (3 * k), (b.drop k).take k]) = tb at *
  generalize evenOdd 64 0 (0 + 1) 1 (horner 64 2 k [fifth k a 0, fifth k a 2, fifth k a 4]) (horner 64 2 k [fifth k a 1, fifth k a 3]) = h at *
  generalize evenOdd 64 1 (1 + 1) 0 (horner 64 2 k [b.take k, (b.drop (2 * k)).take k]) (horner 64 2 k [(b.drop k).take k, b.drop (3 * k)]) = hb at *
  obtain ⟨o1, om, os, ol1, olm, oL1, oLm⟩ := x1
  obtain ⟨ob1, obm, obs, obl1, oblm, obL1, obLm⟩ := xb
  obtain ⟨t1, tm, ts, tl1, tlm, tL1, tLm⟩ := x2
  obtain ⟨tb1, tbm, tbs, tbl1, tblm, tbL1, tbLm⟩ := y2
  obtain ⟨h1, hm', hs, hl1, hlm, hL1, hLm⟩ := xh
  obtain ⟨hb1, hbm, hbs, hbl1, hblm, hbL1, hbLm⟩ := yh
  have kk : k + 1 + (k + 1) = 2 * k + 2 := by omega
  obtain ⟨v0, l0, L0⟩ := hm false o.1 ob.1 (fun h => no h _ _) oL1 obL1 (Nat.le_of_eq (by rw [ol1, obl1])) (Nat.le_of_eq ol1)
  obtain ⟨v1, l1, L1⟩ := hm false o.2.1 ob.2.1 (fun h => no h _ _) oLm obLm (Nat.le_of_eq (by rw [olm, oblm])) (Nat.le_of_eq olm)
  obtain ⟨v2, l2, L2⟩ := hm false t.1 tb.1 (fun h => no h _ _) tL1 tbL1 (Nat.le_of_eq (by rw [tl1, tbl1])) (Nat.le_of_eq tl1)
  obtain ⟨v3, l3, L3⟩ := hm false t.2.1 tb.2.1 (fun h => no h _ _) tLm tbLm (Nat.le_of_eq (by rw [tlm, tblm])) (Nat.le_of_eq tlm)
  obtain ⟨v4, l4, L4⟩ := hm false h.1 hb.1 (fun h => no h _ _) hL1 hbL1 (Nat.le_of_eq (by rw [hl1, hbl1])) (Nat.le_of_eq hl1)
  obtain ⟨v5, l5, L5⟩ := hm false h.2.1 hb.2.1 (fun h => no h _ _) hLm hbLm (Nat.le_of_eq (by rw [hlm, hblm])) (Nat.le_of_eq hlm)
  rw [ol1, obl1, kk] at l0
  rw [olm, oblm, kk] at l1
  rw [tl1, tbl1, kk] at l2
  rw [tlm, tblm, kk] at l3
  rw [hl1, hbl1, kk] at l4
  rw [hlm, hblm, kk] at l5
  generalize mul false o.1 ob.1 = p0 at *
  generalize mul false o.2.1 ob.2.1 = p1 at *
  generalize mul false t.1 tb.1 = p2 at *
  generalize mul false t.2.1 tb.2.1 = p3 at *
  generalize mul false h.1 hb.1 = p4 at *
  generalize mul false h.2.1 hb.2.1 = p5 at *
  generalize mul false (fifth k a 0) (b.take k) = p6 at *
  generalize (if (b.drop (3 * k)).length ≤ (fifth k a 4).length then mul false (fifth k a 4) (b.drop (3 * k))
    else mul false (b.drop (3 * k)) (fifth k a 4)) = p7 at *
  simp only [Int.pow_zero, Int.pow_one, Int.one_mul] at o1 om os t1 tm ts tb1 tbm tbs h1 hm' hs hb1 hbm hbs
  push_cast at o1 om os t1 tm ts tb1 tbm tbs h1 hm' hs hb1 hbm hbs
  generalize value (2 ^ 64) (fifth k a 0) = A0 at *
  generalize value (2 ^ 64) (fifth k a 1) = A1 at *
  generalize value (2 ^ 64) (fifth k a 2) = A2 at *
  generalize value (2 ^ 64) (fifth k a 3) = A3 at *
  generalize value (2 ^ 64) (fifth k a 4) = A4 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) ((b.drop (2 * k)).take k) = B2 at *
  generalize value (2 ^ 64) (b.drop (3 * k)) = B3 at *
  refine ⟨?_, l6', l7⟩
  apply holds_eight
  · refine ⟨l0, L0, rfl, ?_⟩
    rw [v0]; push_cast; rw [o1, ob1]; exact form54_one A0 A1 A2 A3 A4 B0 B1 B2 B3
  · refine ⟨l1, L1, by split <;> rfl, ?_⟩
    rw [v1]; push_cast; rw [om, obm, abs_mul_abs, os, obs]
    by_cases hc : (decide (((A4 : Int) + A2 + A0) - (A3 + A1) < 0) != decide ((B0 : Int) - B1 + B2 - B3 < 0)) = true
    · simp only [hc, ite_true]; exact (form54_minusOne A0 A1 A2 A3 A4 B0 B1 B2 B3).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form54_minusOne A0 A1 A2 A3 A4 B0 B1 B2 B3).1
  · refine ⟨l2, L2, rfl, ?_⟩
    rw [v2]; push_cast; rw [t1, tb1]; exact form54_two A0 A1 A2 A3 A4 B0 B1 B2 B3
  · refine ⟨l3, L3, by split <;> rfl, ?_⟩
    rw [v3]; push_cast; rw [tm, tbm, abs_mul_abs, ts, tbs]
    by_cases hc : (decide ((16 * (A4 : Int) + 4 * A2 + A0) - 2 * (4 * A3 + A1) < 0) != decide ((4 * (B2 : Int) + B0) - 2 * (4 * B3 + B1) < 0)) = true
    · simp only [hc, ite_true]; exact (form54_minusTwo A0 A1 A2 A3 A4 B0 B1 B2 B3).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form54_minusTwo A0 A1 A2 A3 A4 B0 B1 B2 B3).1
  · refine ⟨l4, L4, rfl, ?_⟩
    rw [v4]; push_cast; rw [h1, hb1]; exact form54_half A0 A1 A2 A3 A4 B0 B1 B2 B3
  · refine ⟨l5, L5, by split <;> rfl, ?_⟩
    rw [v5]; push_cast; rw [hm', hbm, abs_mul_abs, hs, hbs]
    by_cases hc : (decide ((16 * (A0 : Int) + 4 * A2 + A4) - 2 * (4 * A1 + A3) < 0) != decide (2 * (4 * (B0 : Int) + B2) - (4 * B1 + B3) < 0)) = true
    · simp only [hc, ite_true]; exact (form54_minusHalf A0 A1 A2 A3 A4 B0 B1 B2 B3).2
    · simp only [hc, Bool.false_eq_true, ite_false]; exact (form54_minusHalf A0 A1 A2 A3 A4 B0 B1 B2 B3).1
  · refine ⟨l6'', L6, rfl, ?_⟩
    rw [v6]; exact (form54_ends A0 A1 A2 A3 A4 B0 B1 B2 B3).1
  · refine ⟨l7', L7, rfl, ?_⟩
    rw [v7]; exact (form54_ends A0 A1 A2 A3 A4 B0 B1 B2 B3).2

/-- The coefficients of the product of a number's fifths and another one's quarters are below four times the square of `β^k`. -/
theorem coeffs54_lt {k : Nat} {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b) (ka : a.length ≤ 5 * k) (kb : b.length ≤ 4 * k) :
    ∀ x ∈ coeffs54 (2 ^ 64) k a b, x < 4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) := by
  have pl : ∀ i, value (2 ^ 64) (fifth k a i) < (2 ^ 64) ^ k := by
    intro i
    apply part_lt
    · simp only [fifth]; split
      · exact (ha.drop _).take _
      · exact ha.drop _
    · simp only [fifth]; split
      · simp only [List.length_take]; exact Nat.min_le_left _ _
      · simp; omega
  have a0 := pl 0; have a1 := pl 1; have a2 := pl 2; have a3 := pl 3; have a4 := pl 4
  have b0 := part_lt (k := k) (hb.take k) (by simp only [List.length_take]; omega)
  have b1 := part_lt (k := k) ((hb.drop k).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b2 := part_lt (k := k) ((hb.drop (2 * k)).take k) (by simp only [List.length_take, List.length_drop]; omega)
  have b3 := part_lt (k := k) (hb.drop (3 * k)) (by simp only [List.length_drop]; omega)
  clear pl
  simp only [coeffs54]
  generalize (2 ^ 64) ^ k = K at *
  generalize value (2 ^ 64) (fifth k a 0) = A0 at *
  generalize value (2 ^ 64) (fifth k a 1) = A1 at *
  generalize value (2 ^ 64) (fifth k a 2) = A2 at *
  generalize value (2 ^ 64) (fifth k a 3) = A3 at *
  generalize value (2 ^ 64) (fifth k a 4) = A4 at *
  generalize value (2 ^ 64) (b.take k) = B0 at *
  generalize value (2 ^ 64) ((b.drop k).take k) = B1 at *
  generalize value (2 ^ 64) ((b.drop (2 * k)).take k) = B2 at *
  generalize value (2 ^ 64) (b.drop (3 * k)) = B3 at *
  have m {x y : Nat} (hx : x < K) (hy : y < K) : x * y < K * K :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy)) (Nat.mul_lt_mul_of_pos_right hx (by omega))
  have := m a0 b0; have := m a0 b1; have := m a1 b0; have := m a0 b2; have := m a1 b1; have := m a2 b0; have := m a0 b3; have := m a1 b2
  have := m a2 b1; have := m a3 b0; have := m a1 b3; have := m a2 b2; have := m a3 b1; have := m a4 b0; have := m a2 b3; have := m a3 b2
  have := m a4 b1; have := m a3 b3; have := m a4 b2; have := m a4 b3
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The product of a number in fifths and one in quarters by the coefficients. -/
theorem coeffs54_sum {β k : Nat} {a b : List Nat} (ka : 4 * k ≤ a.length) (kb : 3 * k ≤ b.length) :
    (coeffs54 β k a b).getD 0 0 + β ^ k * (coeffs54 β k a b).getD 1 0 + (β ^ k) ^ 2 * (coeffs54 β k a b).getD 2 0
      + (β ^ k) ^ 3 * (coeffs54 β k a b).getD 3 0 + (β ^ k) ^ 4 * (coeffs54 β k a b).getD 4 0 + (β ^ k) ^ 5 * (coeffs54 β k a b).getD 5 0
      + (β ^ k) ^ 6 * (coeffs54 β k a b).getD 6 0 + (β ^ k) ^ 7 * (coeffs54 β k a b).getD 7 0 = value β a * value β b := by
  have q : ∀ j, β ^ (j * k) = (β ^ k) ^ j := fun j => by rw [Nat.mul_comm, Nat.pow_mul]
  rw [fifthsOf ka, quarters kb, q 2, q 3, q 4]
  show _ = _
  simp only [coeffs54, List.getD_cons_zero, List.getD_cons_succ]
  generalize β ^ k = K
  generalize value β (fifth k a 0) = A0
  generalize value β (fifth k a 1) = A1
  generalize value β (fifth k a 2) = A2
  generalize value β (fifth k a 3) = A3
  generalize value β (fifth k a 4) = A4
  generalize value β (b.take k) = B0
  generalize value β ((b.drop k).take k) = B1
  generalize value β ((b.drop (2 * k)).take k) = B2
  generalize value β (b.drop (3 * k)) = B3
  grind

/-- **`toom54` is the product,** for the shapes that `Gives54` names. -/
theorem toom54_right : Gives54 (2 ^ 64) (toom54 64) := by
  intro mul a b hm ha hb big m2 m3
  simp only [toom54]
  generalize hk : (a.length + 4) / 5 = k at hm big m2 m3 ⊢
  have kn : a.length ≤ 5 * k := by omega
  have bnd := coeffs54_lt (k := k) ha hb kn m3
  obtain ⟨H, l6, l7⟩ := toom54Products_right hm ha hb big kn m2 m3
  have F := exec_right (by decide) (by decide) bnd (room54 k)
    (toom8Steps (toom54Products 64 mul k a b).2.1 (toom54Products 64 mul k a b).2.2.1 (toom54Products 64 mul k a b).2.2.2) H (toom8Steps_right _ _ _)
  generalize toom54Products 64 mul k a b = P at H F l6 l7 ⊢
  generalize exec 64 P.1 (toom8Steps P.2.1 P.2.2.1 P.2.2.2) = V at F ⊢
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hP⟩ := eightOf (l := P.1) (by rw [H.len]; rfl)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hV⟩ := eightOf (l := V) (by rw [F.len]; rfl)
  rw [hP] at H l6 l7 ⊢
  rw [hV] at F ⊢
  have ev : [v0, v1, v2, v3, v4, v5, v6, v7].take 6 ++ [p0, p1, p2, p3, p4, p5, p6, p7].drop 6 = [v0, v1, v2, v3, v4, v5, p6, p7] := rfl
  rw [ev]
  have cap : 4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) ≤ (2 ^ 64) ^ (2 * k + 2) := by
    have := room54 k
    have : 1 ≤ (2 : Nat) ^ 128 / 4 := by decide
    have := Nat.mul_le_mul_left (4 * ((2 ^ 64) ^ k * (2 ^ 64) ^ k)) this
    omega
  have below {i : Nat} (hi : i < 8) : (coeffs54 (2 ^ 64) k a b).getD i 0 < (2 ^ 64) ^ (2 * k + 2) := by
    have := bnd ((coeffs54 (2 ^ 64) k a b).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [coeffs54]; omega)]; exact List.getElem_mem _)
    omega
  obtain ⟨o0, ol0, oL0⟩ := F.out (i := 0) (by decide) (below (i := 2) (by decide)) (by simp [coeffs54, Form.eval])
  obtain ⟨o1, ol1, oL1⟩ := F.out (i := 1) (by decide) (below (i := 1) (by decide)) (by simp [coeffs54, Form.eval])
  obtain ⟨o2, ol2, oL2⟩ := F.out (i := 2) (by decide) (below (i := 6) (by decide)) (by simp [coeffs54, Form.eval])
  obtain ⟨o3, ol3, oL3⟩ := F.out (i := 3) (by decide) (below (i := 5) (by decide)) (by simp [coeffs54, Form.eval])
  obtain ⟨o4, ol4, oL4⟩ := F.out (i := 4) (by decide) (below (i := 4) (by decide)) (by simp [coeffs54, Form.eval])
  obtain ⟨o5, ol5, oL5⟩ := F.out (i := 5) (by decide) (below (i := 3) (by decide)) (by simp [coeffs54, Form.eval])
  obtain ⟨_, r6⟩ := H.read 6 (by decide) (by simp)
  obtain ⟨_, r7⟩ := H.read 7 (by decide) (by simp)
  have L6 := H.limbs 6 (by simp)
  have L7 := H.limbs 7 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at o0 ol0 oL0 o1 ol1 oL1 o2 ol2 oL2 o3 ol3 oL3 o4 ol4 oL4 o5 ol5 oL5 r6 r7 L6 L7 l6 l7
  have v6' : value (2 ^ 64) p6 = (coeffs54 (2 ^ 64) k a b).getD 0 0 := by
    have e : ((toom8Forms P.2.1 P.2.2.1 P.2.2.2).getD 6 []).eval (coeffs54 (2 ^ 64) k a b) = (((coeffs54 (2 ^ 64) k a b).getD 0 0 : Nat) : Int) := by
      simp only [toom8Forms, coeffs54, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r6; exact_mod_cast r6
  have v7' : value (2 ^ 64) p7 = (coeffs54 (2 ^ 64) k a b).getD 7 0 := by
    have e : ((toom8Forms P.2.1 P.2.2.1 P.2.2.2).getD 7 []).eval (coeffs54 (2 ^ 64) k a b) = (((coeffs54 (2 ^ 64) k a b).getD 7 0 : Nat) : Int) := by
      simp only [toom8Forms, coeffs54, Form.eval, List.getD_cons_zero, List.getD_cons_succ]; push_cast; omega
    rw [e] at r7; exact_mod_cast r7
  obtain ⟨⟨c, cv⟩, cl, cL⟩ := recompose8_right (w := 64) (k := k) (N := a.length + b.length) (v := [v0, v1, v2, v3, v4, v5, p6, p7]) (by decide)
    (by omega) ⟨ol0, oL0, o0⟩ ⟨ol1, oL1, o1⟩ ⟨ol2, oL2, o2⟩ ⟨ol3, oL3, o3⟩ ⟨ol4, oL4, o4⟩ ⟨ol5, oL5, o5⟩ ⟨l6, L6, v6'⟩ ⟨l7, L7, v7'⟩
  have t := coeffs54_sum (β := 2 ^ 64) (k := k) (a := a) (b := b) (by omega) (by omega)
  have pos : 0 < (2 ^ 64) ^ b.length := Nat.pow_pos (by decide)
  refine ⟨exact_of_mod cL cl ?_ ⟨c, ?_⟩, cl, cL⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (value_lt hb))) (Nat.mul_lt_mul_of_pos_right (value_lt ha) pos)
  · generalize (coeffs54 (2 ^ 64) k a b).getD 0 0 = C0 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 1 0 = C1 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 2 0 = C2 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 3 0 = C3 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 4 0 = C4 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 5 0 = C5 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 6 0 = C6 at cv t
    generalize (coeffs54 (2 ^ 64) k a b).getD 7 0 = C7 at cv t
    generalize (2 ^ 64) ^ k = K at cv t
    generalize value (2 ^ 64) (recompose8 64 k [v0, v1, v2, v3, v4, v5, p6, p7]) = R at cv ⊢
    generalize (2 ^ 64) ^ (a.length + b.length) = P at cv ⊢
    generalize value (2 ^ 64) a = VA at t ⊢
    generalize value (2 ^ 64) b = VB at t ⊢
    have t' : ((C0 + K * C1 + K ^ 2 * C2 + K ^ 3 * C3 + K ^ 4 * C4 + K ^ 5 * C5 + K ^ 6 * C6 + K ^ 7 * C7 : Nat) : Int) = ((VA * VB : Nat) : Int) := by
      rw [t]
    push_cast at t' ⊢
    rw [cv, ← t']

/-- **`mul_mag` is the product,** with `multiply` and Toom and Cook's ways for the longer numbers (in three, four and six pieces, and in four by two,
three by two, four by three, five by three, six by three and five by four), for any limits, Karatsuba's from 10 limbs on, given a transform that
is. -/
theorem mulMag_toom_right {θ : Limits} (hk : 10 ≤ θ.karatsuba) (hr : 0 < θ.rows) (hh : 2 ≤ θ.halves) (hq : 2 ≤ θ.squareHalves)
    {takes : List Nat → List Nat → Bool}
    {transform : List Nat → List Nat → List Nat}
    (ht : ∀ a b, Limbs (2 ^ 64) a → Limbs (2 ^ 64) b → value (2 ^ 64) (transform a b) = value (2 ^ 64) a * value (2 ^ 64) b ∧ Limbs (2 ^ 64) (transform a b))
    {same : Bool} {xs ys : List Nat} (hs : same = true → xs = ys) (hx : Limbs (2 ^ 64) xs) (hy : Limbs (2 ^ 64) ys) :
    let m := mulMag 64 θ takes transform (fun s a b => ofLength 64 θ a.length s a b) (fun s a b => multiply 64 θ (toom3 64) (toom4 64) (toom6 64) (toom42 64) (toom32 64) (toom43 64) (toom53 64) (toom63 64) (toom54 64) a.length s a b) same xs ys
    value (2 ^ 64) m = value (2 ^ 64) xs * value (2 ^ 64) ys ∧ Limbs (2 ^ 64) m ∧ Normal m :=
  mulMag_multiply_right (by decide) hk hr hh hq toom3_right toom4_right toom6_right toom42_right toom32_right toom43_right toom53_right
    toom63_right toom54_right ht hs hx hy

end BigNumbers

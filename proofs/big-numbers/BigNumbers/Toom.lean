import BigNumbers.Karatsuba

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
| `exact`, `dbm` | `engines/slean-base/src/mag/toom.rs` `exact` | `67541594` |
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
  deriving Repr

/-- What a step does to the limbs, as the code does it. -/
def Step.exec (w : Nat) (b : List (List Nat)) : Step → List (List Nat)
  | .add r x => b.set r (sum (2 ^ w) (b.getD r []) (b.getD x [])).1
  | .sub r x => b.set r (difference (2 ^ w) (b.getD r []) (b.getD x [])).1
  | .comb r x R X op => b.set r (combined w R X op (b.getD r []) (b.getD x []))
  | .exact r S D => b.set r (BigNumbers.exact w S D (b.getD r []))
  | .addMul r x c => b.set r (BigNumbers.addMul (2 ^ w) [c] [0] (b.getD r []) (b.getD x [])).1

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

/-- **A step that can be done on the forms keeps what's said of the limbs,** at coefficients below `cap`. -/
theorem Step.exec_right {w n L room cap : Nat} (hw : 0 < w) {c : List Nat} (hc : ∀ x ∈ c, x < cap) (hcap : cap * room ≤ (2 ^ w) ^ L)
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

/-- **A program that can be done on the forms keeps what's said of the limbs.** -/
theorem exec_right {w n L room cap : Nat} (hw : 0 < w) {c : List Nat} (hc : ∀ x ∈ c, x < cap) (hcap : cap * room ≤ (2 ^ w) ^ L) :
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
      exact ih (Step.exec_right hw hc hcap h s e) hr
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
  have F := exec_right (by decide) bnd (room3 k) (toom3Steps (toom3Products 64 mul same k a b).2) H (toom3Steps_right _)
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
    (L3 : Limbs (2 ^ w) a3) (l0 : a0.length = k) (l1 : a1.length = k) (l2 : a2.length = k) (l3 : a3.length ≤ k) :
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
    (ha.drop (3 * k)) l0 l1 l2 l3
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
  have F := exec_right (by decide) bnd (room4 k)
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
  have xa := atOne_right (w := 64) (by omega) (ha.take k) ((ha.drop k).take k) ((ha.drop (2 * k)).take k) (ha.drop (3 * k)) pa0 q0 q2 q3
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
  have F := exec_right (by decide) bnd (room3 k) (toom3Steps (toom42Products 64 mul k a b).2) H (toom3Steps_right _)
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

/-- **`mul_mag` is the product,** with `multiply` and Toom and Cook's ways (in three, in four, and in four by two pieces) for the longer numbers, for any
limits (Toom-4/2's from 7 limbs on),
given a transform that is. -/
theorem mulMag_toom_right {θ : Limits} (hk : 2 ≤ θ.karatsuba) (h42' : 7 ≤ θ.toom42) (hr : 0 < θ.rows) {takes : List Nat → List Nat → Bool}
    {transform : List Nat → List Nat → List Nat}
    (ht : ∀ a b, Limbs (2 ^ 64) a → Limbs (2 ^ 64) b → value (2 ^ 64) (transform a b) = value (2 ^ 64) a * value (2 ^ 64) b ∧ Limbs (2 ^ 64) (transform a b))
    {same : Bool} {xs ys : List Nat} (hs : same = true → xs = ys) (hx : Limbs (2 ^ 64) xs) (hy : Limbs (2 ^ 64) ys) :
    let m := mulMag 64 θ takes transform (fun s a b => multiply 64 θ (toom3 64) (toom4 64) (toom42 64) a.length s a b) same xs ys
    value (2 ^ 64) m = value (2 ^ 64) xs * value (2 ^ 64) ys ∧ Limbs (2 ^ 64) m ∧ Normal m :=
  mulMag_multiply_right (by decide) hk h42' hr toom3_right toom4_right toom42_right ht hs hx hy

end BigNumbers

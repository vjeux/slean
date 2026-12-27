import BigNumbers.Gcd
import BigNumbers.Signs

/-!
# Lehmer's steps

`gcd_by` takes numbers of more than two limbs down by Lehmer's steps (Knuth, TAOCP vol. 2, 4.5.2, Algorithm L; Jebelean's two words of precision): the
top limbs of both give some quotients of Euclid's steps, and their cosequences make a matrix that's applied to the whole numbers by two linear combinations.
**Why the result is right whatever the top limbs give:** the cosequences of any quotients make a matrix of determinant ±1 (`start_det`), and such a matrix
keeps the gcd (`gcd_unimodular`); the combinations are computed exactly, or said to be below 0 (`linComb_right`); and a step is taken only where both
numbers get smaller, the larger first, so that the loop ends (`lehmerLoop_right`). Which quotients the top limbs give, and where they stop, is
`lehmer_simulate`'s, and isn't asked for here: `qs` stands for it. A division where they give none, and the half-gcds' rounds for numbers of 1,500 limbs
and more, are taken for what they are (`gcdBy_right`'s `hgcd`: each round's matrix is a product of division steps, checked modulo a prime).

| here | in the code | as read |
|---|---|---|
| `combStep`, `combLoop`, `linComb` | `engines/slean-base/src/mag/gcd.rs` `lin_comb_into` | `1e82384e` |
| `cosequence`, `start` | `engines/slean-base/src/mag/gcd.rs` `lehmer_simulate` | `5d75154e` |
| `lehmerStep` | `engines/slean-base/src/mag/gcd.rs` `lehmer_step` | `af1b7501` |
| `lehmerLoop`, `gcdTail`, `gcdBy` | `engines/slean-base/src/mag/gcd.rs` `gcd_by` | `de109dc4` |
-/

namespace BigNumbers

/-- `lin_comb_into`'s step on the limbs `p` of the one number and `q` of the other: the limb of `pm·p + cp - (nm·q + cn) - borrow`, and what goes on:
the products' high limbs and the borrow. -/
def combStep (β pm nm p q cp cn : Nat) (borrow : Bool) : Nat × Nat × Nat × Bool :=
  let s := pm * p + cp
  let t := nm * q + cn
  let d := (β + s % β - t % β) % β
  let o1 := decide (s % β < t % β)
  let d' := (β + d - borrow.toNat) % β
  let o2 := decide (d < borrow.toNat)
  (d', s / β, t / β, o1 || o2)

/-- `lin_comb_into`'s loops, on two lists of limbs of one length (the code takes 0 for the limbs that the shorter one hasn't). -/
def combLoop (β pm nm : Nat) : List Nat → List Nat → Nat → Nat → Bool → List Nat × Nat × Nat × Bool
  | p :: ps, q :: qs, cp, cn, b =>
    let s := combStep β pm nm p q cp cn b
    let r := combLoop β pm nm ps qs s.2.1 s.2.2.1 s.2.2.2
    (s.1 :: r.1, r.2)
  | _, _, cp, cn, b => ([], cp, cn, b)

theorem combStep_right {β pm nm p q cp cn : Nat} (b : Bool) (hβ : 1 < β) (hp : p < β) (hq : q < β) (hpm : pm < β) (hnm : nm < β)
    (hcp : cp < β) (hcn : cn < β) :
    let r := combStep β pm nm p q cp cn b
    (r.1 : Int) + β * ((r.2.1 : Int) - r.2.2.1 - r.2.2.2.toNat) = (pm * p + cp : Nat) - (nm * q + cn : Nat) - b.toNat
      ∧ r.1 < β ∧ r.2.1 < β ∧ r.2.2.1 < β := by
  simp only [combStep]
  have h0 : 0 < β := by omega
  -- the products and what's below have room in two limbs, the high one below `β`
  have room {a x c : Nat} (ha : a < β) (hx : x < β) (hc : c < β) : (a * x + c) / β < β := by
    rw [Nat.div_lt_iff_lt_mul h0]
    have : a * x ≤ (β - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)
    have : (β - 1) * (β - 1) + β ≤ β * β := by
      obtain ⟨k, rfl⟩ : ∃ k, β = k + 1 := ⟨β - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; grind
    omega
  refine ⟨?_, Nat.mod_lt _ h0, room hpm hp hcp, room hnm hq hcn⟩
  generalize hs : pm * p + cp = s
  generalize ht : nm * q + cn = t
  have es := Nat.div_add_mod s β
  have et := Nat.div_add_mod t β
  have ls := Nat.mod_lt s h0
  have lt := Nat.mod_lt t h0
  generalize s / β = sh at *
  generalize s % β = sl at *
  generalize t / β = th at *
  generalize t % β = tl at *
  have hb := b.toNat_le
  generalize b.toNat = bn at *
  by_cases c1 : sl < tl
  · have d1 : (β + sl - tl) % β = β + sl - tl := Nat.mod_eq_of_lt (by omega)
    have n2 : ¬ (β + sl - tl < bn) := by omega
    have d2 : (β + (β + sl - tl) - bn) % β = β + sl - tl - bn := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [c1, decide_true, d1, n2, decide_false, Bool.true_or, Bool.toNat_true, d2]
    rw [← es, ← et]
    have : ((β + sl - tl - bn : Nat) : Int) = β + sl - tl - bn := by omega
    push_cast
    rw [this]
    grind
  · have d1 : (β + sl - tl) % β = sl - tl := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [c1, decide_false, d1, Bool.false_or]
    by_cases c2 : sl - tl < bn
    · have d2 : (β + (sl - tl) - bn) % β = β + (sl - tl) - bn := Nat.mod_eq_of_lt (by omega)
      simp only [c2, decide_true, Bool.toNat_true, d2]
      rw [← es, ← et]
      have : ((β + (sl - tl) - bn : Nat) : Int) = β + sl - tl - bn := by omega
      push_cast
      rw [this]
      grind
    · have d2 : (β + (sl - tl) - bn) % β = sl - tl - bn := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [c2, decide_false, Bool.toNat_false, d2]
      rw [← es, ← et]
      have : ((sl - tl - bn : Nat) : Int) = sl - tl - bn := by omega
      push_cast
      rw [this]
      grind

theorem combLoop_right {β pm nm : Nat} (hβ : 1 < β) (hpm : pm < β) (hnm : nm < β) {ps qs : List Nat} (h : ps.length = qs.length)
    (lp : Limbs β ps) (lq : Limbs β qs) {cp cn : Nat} (hcp : cp < β) (hcn : cn < β) (b : Bool) :
    let r := combLoop β pm nm ps qs cp cn b
    (value β r.1 : Int) + (β : Int) ^ ps.length * ((r.2.1 : Int) - r.2.2.1 - r.2.2.2.toNat)
        = (pm * value β ps : Nat) - (nm * value β qs : Nat) + ((cp : Int) - cn - b.toNat)
      ∧ r.1.length = ps.length ∧ Limbs β r.1 ∧ r.2.1 < β ∧ r.2.2.1 < β := by
  induction ps generalizing qs cp cn b with
  | nil =>
    cases qs with
    | nil => simp [combLoop, value, Limbs.nil, hcp, hcn]
    | cons q qs => simp at h
  | cons p ps ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      obtain ⟨hp, lps⟩ := Limbs.cons.1 lp
      obtain ⟨hq, lqs⟩ := Limbs.cons.1 lq
      obtain ⟨e, l1, l2, l3⟩ := combStep_right b hβ hp hq hpm hnm hcp hcn
      simp only [combLoop]
      generalize combStep β pm nm p q cp cn b = st at *
      obtain ⟨v, n, l, a2, a3⟩ := ih (qs := qs) (by simpa using h) lps lqs l2 l3 st.2.2.2
      generalize combLoop β pm nm ps qs st.2.1 st.2.2.1 st.2.2.2 = r at *
      refine ⟨?_, by simp [n], Limbs.cons.2 ⟨l1, l⟩, a2, a3⟩
      simp only [value, List.length_cons]
      push_cast at e v ⊢
      rw [Int.pow_succ]
      have : (pm : Int) * (p + β * value β ps) = pm * p + β * (pm * value β ps) := by grind
      have : (nm : Int) * (q + β * value β qs) = nm * q + β * (nm * value β qs) := by grind
      grind

/-- The limbs of a number with zeros above, to `n` limbs. -/
def padTo (n : Nat) (xs : List Nat) : List Nat := xs ++ List.replicate (n - xs.length) 0

theorem padTo_right {β n : Nat} (hβ : 0 < β) {xs : List Nat} (hx : Limbs β xs) (h : xs.length ≤ n) :
    value β (padTo n xs) = value β xs ∧ (padTo n xs).length = n ∧ Limbs β (padTo n xs) :=
  ⟨by rw [padTo, value_append, value_zeros, Nat.mul_zero, Nat.add_zero], by simp [padTo]; omega, Limbs.append.2 ⟨hx, Limbs.zeros hβ _⟩⟩

/-- `lin_comb_into`: `pm·pv - nm·nv`, and whether that's no less than 0. -/
def linComb (β : Nat) (pv : List Nat) (pm : Nat) (nv : List Nat) (nm : Nat) : List Nat × Bool :=
  let n := max pv.length nv.length
  let r := combLoop β pm nm (padTo n pv) (padTo n nv) 0 0 false
  let top := (β + r.2.1 - r.2.2.1) % β
  let o1 := decide (r.2.1 < r.2.2.1)
  let top' := (β + top - r.2.2.2.toNat) % β
  let o2 := decide (top < r.2.2.2.toNat)
  (norm (r.1 ++ [top']), !(o1 || o2))

/-- **`lin_comb_into` is `pm·pv - nm·nv`** where that's no less than 0, and says so; else it says that it's below 0. -/
theorem linComb_right {β pm nm : Nat} (hβ : 1 < β) (hpm : pm < β) (hnm : nm < β) {pv nv : List Nat} (lp : Limbs β pv) (ln : Limbs β nv) :
    ((linComb β pv pm nv nm).2 = true → value β (linComb β pv pm nv nm).1 + nm * value β nv = pm * value β pv)
      ∧ ((linComb β pv pm nv nm).2 = false → pm * value β pv < nm * value β nv)
      ∧ Limbs β (linComb β pv pm nv nm).1 ∧ Normal (linComb β pv pm nv nm).1 := by
  have h0 : 0 < β := by omega
  obtain ⟨vp, np, lpp⟩ := padTo_right (n := max pv.length nv.length) h0 lp (by omega)
  obtain ⟨vn, nn, lnn⟩ := padTo_right (n := max pv.length nv.length) h0 ln (by omega)
  obtain ⟨e, len, l, a2, a3⟩ := combLoop_right hβ hpm hnm (by omega) lpp lnn h0 h0 false (pm := pm) (nm := nm)
  rw [vp, vn, np] at e
  rw [np] at len
  simp only [linComb]
  generalize combLoop β pm nm (padTo (max pv.length nv.length) pv) (padTo (max pv.length nv.length) nv) 0 0 false = r at *
  generalize max pv.length nv.length = n at *
  obtain ⟨ds, cp, cn, b⟩ := r
  simp only at e len l a2 a3 ⊢
  have lds := value_lt l
  rw [len] at lds
  have hb := b.toNat_le
  generalize b.toNat = bn at *
  simp only [Bool.toNat_false, Int.cast_ofNat_Int, Int.sub_zero, Int.add_zero] at e
  push_cast at e
  -- `top'` is `cp - cn - b` where that's no less than 0
  have lt' {x : Nat} : (β + x - bn) % β < β := Nat.mod_lt _ h0
  have ltop : (β + cp - cn) % β < β := Nat.mod_lt _ h0
  refine ⟨?_, ?_, (Limbs.append.2 ⟨l, Limbs.cons.2 ⟨lt', .nil⟩⟩).norm, norm_normal _⟩
  · intro ok
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at ok
    obtain ⟨c1, c2⟩ := ok
    have t1 : (β + cp - cn) % β = cp - cn := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [t1] at c2 ⊢
    have t2 : (β + (cp - cn) - bn) % β = cp - cn - bn := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [t2, value_norm, value_append, len]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    have : ((cp - cn - bn : Nat) : Int) = cp - cn - bn := by omega
    have e' : ((value β ds + β ^ n * (cp - cn - bn) : Nat) : Int) = pm * value β pv - nm * value β nv := by
      push_cast; rw [this]; exact e
    omega
  · intro bad
    simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at bad
    -- what's above all limbs is below 0, and they can't make up for it
    have neg : (cp : Int) - cn - bn ≤ -1 := by
      rcases bad with c | c
      · omega
      · have : (β + cp - cn) % β = cp - cn := by
          by_cases c1 : cp < cn
          · omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        omega
    have pos : (0 : Int) < (β : Int) ^ n := by exact_mod_cast Nat.pow_pos h0
    have : (β : Int) ^ n * ((cp : Int) - cn - bn) ≤ -((β : Int) ^ n) := by
      have := Int.mul_le_mul_of_nonneg_left neg (Int.le_of_lt pos)
      simpa using this
    have lds' : (value β ds : Int) < (β : Int) ^ n := by exact_mod_cast lds
    have : (pm * value β pv : Int) - nm * value β nv < 0 := by omega
    exact_mod_cast (by omega : (pm * value β pv : Int) < nm * value β nv)

theorem int_dvd_combination {g x y : Int} (a b : Int) (hx : g ∣ x) (hy : g ∣ y) : g ∣ a * x + b * y :=
  Int.dvd_add (Int.dvd_trans hx (Int.dvd_mul_left a x)) (Int.dvd_trans hy (Int.dvd_mul_left b y))

/-- **A matrix of determinant ±1 keeps the greatest common divisor** of two numbers that it takes to two others. -/
theorem gcd_unimodular {x y x' y' : Nat} {a b c d : Int} (hx : (x' : Int) = a * x + b * y) (hy : (y' : Int) = c * x + d * y)
    (det : a * d - b * c = 1 ∨ a * d - b * c = -1) : Nat.gcd x' y' = Nat.gcd x y := by
  have back : ∃ e : Int, (e * x : Int) = d * x' + (-b) * y' ∧ (e * y : Int) = (-c) * x' + a * y' ∧ (e = 1 ∨ e = -1) := by
    refine ⟨a * d - b * c, ?_, ?_, det⟩
    · rw [hx, hy]; grind
    · rw [hx, hy]; grind
  obtain ⟨e, ex, ey, he⟩ := back
  have unit {g : Int} {z : Int} (h : g ∣ e * z) : g ∣ z := by
    rcases he with he | he <;> subst he
    · simpa using h
    · have := Int.dvd_neg.2 h; simpa using this
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h := int_dvd_combination (g := (Nat.gcd x' y' : Int)) d (-b) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x' y')) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x' y'))
      rw [← ex] at h
      exact Int.natCast_dvd_natCast.1 (unit h)
    · have h := int_dvd_combination (g := (Nat.gcd x' y' : Int)) (-c) a (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x' y')) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x' y'))
      rw [← ey] at h
      exact Int.natCast_dvd_natCast.1 (unit h)
  · apply Nat.dvd_gcd
    · have h := int_dvd_combination (g := (Nat.gcd x y : Int)) a b (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x y)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x y))
      rw [← hx] at h
      exact Int.natCast_dvd_natCast.1 h
    · have h := int_dvd_combination (g := (Nat.gcd x y : Int)) c d (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x y)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x y))
      rw [← hy] at h
      exact Int.natCast_dvd_natCast.1 h

/-! ## Lehmer's steps -/

/-- `lehmer_simulate`'s cosequences after the quotients `qs`: each one takes `(u0, u1, u2)` to `(u1, u2, u1 + q·u2)`, the same for `v`, and turns `even`.
Which quotients they are, the top limbs of the numbers decide, and where they stop; whatever they are, the matrix has determinant ±1. -/
def cosequence : List Nat → (Nat × Nat × Nat) × (Nat × Nat × Nat) × Bool → (Nat × Nat × Nat) × (Nat × Nat × Nat) × Bool
  | [], s => s
  | q :: qs, ((_, u1, u2), (_, v1, v2), even) => cosequence qs ((u1, u2, u1 + q * u2), (v1, v2, v1 + q * v2), !even)

theorem cosequence_det (qs : List Nat) (u0 u1 u2 v0 v1 v2 : Nat) (even : Bool)
    (h12 : (u1 * v2 : Int) - u2 * v1 = if even then -1 else 1) (h01 : qs = [] → (u0 * v1 : Int) - u1 * v0 = if even then 1 else -1) :
    let r := cosequence qs ((u0, u1, u2), (v0, v1, v2), even)
    (r.1.1 * r.2.1.2.1 : Int) - r.1.2.1 * r.2.1.1 = if r.2.2 then 1 else -1 := by
  induction qs generalizing u0 u1 u2 v0 v1 v2 even with
  | nil => exact h01 rfl
  | cons q qs ih =>
    simp only [cosequence]
    apply ih
    · push_cast
      cases even <;> simp at h12 ⊢ <;> grind
    · intro _
      cases even <;> simp at h12 ⊢ <;> grind

/-- What `lehmer_simulate` starts from: `(0, 1, 0)`, `(0, 0, 1)`, and not `even`. -/
def start : (Nat × Nat × Nat) × (Nat × Nat × Nat) × Bool := ((0, 1, 0), (0, 0, 1), false)

theorem start_det (qs : List Nat) (h : qs ≠ []) :
    let r := cosequence qs start
    (r.1.1 * r.2.1.2.1 : Int) - r.1.2.1 * r.2.1.1 = if r.2.2 then 1 else -1 := by
  match qs, h with
  | q :: qs, _ =>
    simp only [start, cosequence]
    apply cosequence_det
    · simp
    · intro _; simp

/-- `lehmer_step`: with the cosequences of the quotients `qs` that the top limbs give, the two linear combinations; none where the matrix is the
identity's (`v0 = 0`), a combination is below 0, or the new numbers aren't two smaller ones, the larger first: the caller divides then. -/
def lehmerStep (qs : List Nat) (x y : List Nat) : Option (List Nat × List Nat) :=
  let r := cosequence qs start
  let (u0, u1, v0, v1, even) := (r.1.1, r.1.2.1, r.2.1.1, r.2.1.2.1, r.2.2)
  if v0 = 0 ∨ 2 ^ 64 ≤ u0 ∨ 2 ^ 64 ≤ u1 ∨ 2 ^ 64 ≤ v0 ∨ 2 ^ 64 ≤ v1 then none else
  let (a, b) := if even then (linComb (2 ^ 64) x u0 y v0, linComb (2 ^ 64) y v1 x u1)
    else (linComb (2 ^ 64) y v0 x u0, linComb (2 ^ 64) x u1 y v1)
  if a.2 ∧ b.2 ∧ value (2 ^ 64) b.1 ≤ value (2 ^ 64) a.1 ∧ value (2 ^ 64) a.1 < value (2 ^ 64) x ∧ value (2 ^ 64) b.1 < value (2 ^ 64) y
  then some (a.1, b.1) else none

/-- **A step of Lehmer's keeps the gcd**, and makes both numbers smaller, the larger first. -/
theorem lehmerStep_right {qs x y x' y' : List Nat} (hx : Limbs (2 ^ 64) x) (hy : Limbs (2 ^ 64) y) (h : lehmerStep qs x y = some (x', y')) :
    Nat.gcd (value (2 ^ 64) x') (value (2 ^ 64) y') = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
      ∧ value (2 ^ 64) y' ≤ value (2 ^ 64) x' ∧ value (2 ^ 64) x' < value (2 ^ 64) x ∧ value (2 ^ 64) y' < value (2 ^ 64) y
      ∧ Limbs (2 ^ 64) x' ∧ Limbs (2 ^ 64) y' ∧ Normal x' ∧ Normal y' := by
  have hβ : 1 < 2 ^ 64 := by decide
  simp only [lehmerStep] at h
  split at h
  · cases h
  rename_i c
  simp only [not_or, Nat.not_le] at c
  obtain ⟨nz, l0, l1, l2, l3⟩ := c
  have qne : qs ≠ [] := by
    intro e; subst e; simp [start, cosequence] at nz
  have det := start_det qs qne
  generalize cosequence qs start = r at *
  obtain ⟨⟨u0, u1, u2⟩, ⟨v0, v1, v2⟩, even⟩ := r
  simp only at nz l0 l1 l2 l3 det h ⊢
  generalize hX : value (2 ^ 64) x = X
  generalize hY : value (2 ^ 64) y = Y
  cases even
  · simp only [Bool.false_eq_true, ite_false] at h det
    obtain ⟨a1, a2, la, na⟩ := linComb_right hβ l2 l0 hy hx (pm := v0) (nm := u0)
    obtain ⟨b1, b2, lb, nb⟩ := linComb_right hβ l1 l3 hx hy (pm := u1) (nm := v1)
    split at h
    · rename_i ok
      cases h
      obtain ⟨oa, ob, le, ltx, lty⟩ := ok
      have ea := a1 oa
      have eb := b1 ob
      rw [hX, hY] at ea eb
      refine ⟨?_, le, by rw [hX] at ltx; exact ltx, by rw [hY] at lty; exact lty, la, lb, na, nb⟩
      apply gcd_unimodular (a := -(u0 : Int)) (b := v0) (c := u1) (d := -(v1 : Int))
      · rw [Int.neg_mul]; have := congrArg (fun n : Nat => (n : Int)) ea; push_cast at this; omega
      · rw [Int.neg_mul]; have := congrArg (fun n : Nat => (n : Int)) eb; push_cast at this; omega
      · right; grind
    · cases h
  · simp only [ite_true] at h det
    obtain ⟨a1, a2, la, na⟩ := linComb_right hβ l0 l2 hx hy (pm := u0) (nm := v0)
    obtain ⟨b1, b2, lb, nb⟩ := linComb_right hβ l3 l1 hy hx (pm := v1) (nm := u1)
    split at h
    · rename_i ok
      cases h
      obtain ⟨oa, ob, le, ltx, lty⟩ := ok
      have ea := a1 oa
      have eb := b1 ob
      rw [hX, hY] at ea eb
      refine ⟨?_, le, by rw [hX] at ltx; exact ltx, by rw [hY] at lty; exact lty, la, lb, na, nb⟩
      apply gcd_unimodular (a := (u0 : Int)) (b := -(v0 : Int)) (c := -(u1 : Int)) (d := v1)
      · rw [Int.neg_mul]; have := congrArg (fun n : Nat => (n : Int)) ea; push_cast at this; omega
      · rw [Int.neg_mul]; have := congrArg (fun n : Nat => (n : Int)) eb; push_cast at this; omega
      · left; grind
    · cases h

/-! ## The loop, and what's left -/

/-- `gcd_by`'s loop of Lehmer's steps, while the larger number has more than two limbs and the smaller more than one: a step where the top limbs give
one (`qs x y`, the quotients that `lehmer_simulate` finds there), else a division, of which the remainder is taken for what it is. -/
def lehmerLoop (qs : List Nat → List Nat → List Nat) : (fuel : Nat) → List Nat → List Nat → List Nat × List Nat
  | 0, x, y => (x, y)
  | fuel + 1, x, y =>
    if 2 < x.length ∧ 1 < y.length then
      match lehmerStep (qs x y) x y with
      | some (x', y') => lehmerLoop qs fuel x' y'
      | none => lehmerLoop qs fuel y (limbsOf (2 ^ 64) (value (2 ^ 64) x % value (2 ^ 64) y))
    else (x, y)

theorem lehmerLoop_right (qs : List Nat → List Nat → List Nat) {fuel : Nat} {x y : List Nat} (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y)
    (le : value (2 ^ 64) y ≤ value (2 ^ 64) x) (enough : value (2 ^ 64) x + value (2 ^ 64) y < fuel) :
    let r := lehmerLoop qs fuel x y
    Nat.gcd (value (2 ^ 64) r.1) (value (2 ^ 64) r.2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
      ∧ value (2 ^ 64) r.2 ≤ value (2 ^ 64) r.1 ∧ ¬ (2 < r.1.length ∧ 1 < r.2.length) ∧ Held (2 ^ 64) r.1 ∧ Held (2 ^ 64) r.2 := by
  induction fuel generalizing x y with
  | zero => omega
  | succ fuel ih =>
    simp only [lehmerLoop]
    split
    · rename_i c
      have pos : 0 < value (2 ^ 64) y := by
        have := hy.2.le_value (β := 2 ^ 64) (by intro e; rw [e] at c; simp at c)
        have : 0 < (2 ^ 64) ^ (y.length - 1) := Nat.pow_pos (by decide)
        omega
      split
      · rename_i x' y' e
        obtain ⟨g, le', lx, ly, l1, l2, n1, n2⟩ := lehmerStep_right hx.1 hy.1 e
        obtain ⟨a, b, c', d, f⟩ := ih ⟨l1, n1⟩ ⟨l2, n2⟩ le' (by omega)
        exact ⟨by rw [a, g], b, c', d, f⟩
      · obtain ⟨v, h⟩ := limbsOf_right (β := 2 ^ 64) (by decide) (value (2 ^ 64) x % value (2 ^ 64) y)
        have lt := Nat.mod_lt (value (2 ^ 64) x) pos
        obtain ⟨a, b, c', d, f⟩ := ih hy h (by rw [v]; omega) (by rw [v]; omega)
        refine ⟨?_, b, c', d, f⟩
        rw [a, v, Nat.gcd_comm (value (2 ^ 64) y), ← Nat.gcd_rec, Nat.gcd_comm]
    · rename_i c
      exact ⟨rfl, le, c, hx, hy⟩

/-- What `gcd_by` does with what's left: the larger one where the smaller is 0, `gcd_limb` of a limb and the remainder by it, `gcd_words` of two limbs
each. -/
def gcdTail (rest : List Nat → Nat → Nat) (x y : List Nat) : Nat :=
  match y with
  | [] => value (2 ^ 64) x
  | [d] => gcdByLimb rest x d
  | _ => gcdTwoWords (value (2 ^ 64) x) (value (2 ^ 64) y)

theorem gcdTail_right {rest : List Nat → Nat → Nat} (hr : Rest rest) {x y : List Nat} (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y) (le : value (2 ^ 64) y ≤ value (2 ^ 64) x)
    (short : ¬ (2 < x.length ∧ 1 < y.length)) : gcdTail rest x y = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y) := by
  have ly := length_le (by decide) hx hy le
  match y, hy, le, short, ly with
  | [], _, _, _, _ => simp [gcdTail, value]
  | [d], hy, le, _, _ =>
    have ld := (Limbs.cons.1 hy.1).1
    have hd : 0 < d := by
      have := hy.2.le_value (β := 2 ^ 64) (by simp)
      simp [value] at this; omega
    show gcdByLimb rest x d = _
    have x0 : x ≠ [] := by intro z; subst z; simp [value] at le; omega
    rw [gcdByLimb_right hr hx.1 hx.2 x0 hd ld]
    simp [value]
  | a :: b :: y, hy, le, short, ly =>
    have : x.length = 2 := by simp at short ly; omega
    have yl : y = [] := by
      apply List.length_eq_zero_iff.1; simp at ly; omega
    subst yl
    show gcdTwoWords _ _ = _
    exact gcdTwoWords_right (value_lt_pow (n := 2) hx.1 (by omega)) (value_lt_pow (n := 2) hy.1 (by simp))

/-- `gcd_by`: the larger one first; the half-gcds' rounds for numbers of 1,500 limbs and more (`hgcd`, taken: each round is a matrix of determinant
±1 that's checked modulo a prime, and a division); Lehmer's steps; and what's left. -/
def gcdBy (qs : List Nat → List Nat → List Nat) (hgcd : List Nat → List Nat → List Nat × List Nat) (rest : List Nat → Nat → Nat) (a b : List Nat) :
    Nat :=
  let (x, y) := if value (2 ^ 64) b ≤ value (2 ^ 64) a then (a, b) else (b, a)
  let (x, y) := hgcd x y
  let r := lehmerLoop qs (value (2 ^ 64) x + value (2 ^ 64) y + 1) x y
  gcdTail rest r.1 r.2

/-- **`gcd_by` is `Nat.gcd`**, whatever quotients the top limbs give, with the half-gcds' rounds taken for what they are. -/
theorem gcdBy_right (qs : List Nat → List Nat → List Nat) {hgcd : List Nat → List Nat → List Nat × List Nat} {rest : List Nat → Nat → Nat}
    (hr : Rest rest) (hh : ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x →
      Nat.gcd (value (2 ^ 64) (hgcd x y).1) (value (2 ^ 64) (hgcd x y).2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
        ∧ value (2 ^ 64) (hgcd x y).2 ≤ value (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).2)
    {a b : List Nat} (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) :
    gcdBy qs hgcd rest a b = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
  have order : ∃ x y, (x, y) = (if value (2 ^ 64) b ≤ value (2 ^ 64) a then (a, b) else (b, a)) ∧ Held (2 ^ 64) x ∧ Held (2 ^ 64) y
      ∧ value (2 ^ 64) y ≤ value (2 ^ 64) x ∧ Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y) = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
    by_cases h : value (2 ^ 64) b ≤ value (2 ^ 64) a
    · exact ⟨a, b, by simp [h], ha, hb, h, rfl⟩
    · exact ⟨b, a, by simp [h], hb, ha, by omega, Nat.gcd_comm _ _⟩
  obtain ⟨x, y, e, hx, hy, le, g⟩ := order
  simp only [gcdBy, ← e]
  obtain ⟨g1, le1, h1, h2⟩ := hh x y hx hy le
  generalize hgcd x y = p at *
  obtain ⟨x', y'⟩ := p
  simp only at g1 le1 h1 h2 ⊢
  obtain ⟨g2, le2, short, h3, h4⟩ := lehmerLoop_right qs h1 h2 le1 (Nat.lt_succ_self _) (fuel := value (2 ^ 64) x' + value (2 ^ 64) y' + 1)
  rw [gcdTail_right hr h3 h4 le2 short, g2, g1, g]

/-- **`gcd_mag` is `Nat.gcd`, with `gcd_by` for what it asks** (`gcdMag_right` took it for `Nat.gcd`): whatever the top limbs give, with the half-gcds'
rounds taken for what they are. -/
theorem gcdMag_lehmer (qs : List Nat → List Nat → List Nat) {hgcd : List Nat → List Nat → List Nat × List Nat} {rest : List Nat → Nat → Nat}
    (hr : Rest rest) (hh : ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x →
      Nat.gcd (value (2 ^ 64) (hgcd x y).1) (value (2 ^ 64) (hgcd x y).2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
        ∧ value (2 ^ 64) (hgcd x y).2 ≤ value (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).2)
    {a b : List Nat} (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) :
    gcdMag rest (fun x y => gcdBy qs hgcd rest (limbsOf (2 ^ 64) x) (limbsOf (2 ^ 64) y)) a b = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
  apply gcdMag_right hr _ ha.1 hb.1 ha.2 hb.2
  intro x y _ _
  obtain ⟨vx, hx⟩ := limbsOf_right (β := 2 ^ 64) (by decide) x
  obtain ⟨vy, hy⟩ := limbsOf_right (β := 2 ^ 64) (by decide) y
  rw [gcdBy_right qs hr hh hx hy, vx, vy]

end BigNumbers

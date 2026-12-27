import BigNumbers.Transform
import BigNumbers.Gcd
import BigNumbers.LongDivision

/-!
# Schönhage and Strassen's transform, on limbs

`fft.rs`, as GMP multiplies long numbers (its manual, "FFT Multiplication"): the transform and its way back on numbers modulo `β^n + 1` (`forwardF_right`,
`backwardF_right`); a product modulo `β^n + 1` by pieces, their transforms and their products (`fermatF_right`); one modulo `β^n − 1` from those modulo
`β^(n/2) ± 1` (`wrappedF_right`); and the whole product as that (`productF_right`), for shapes such as `shape` makes (`shapeF_shapes`).

**What's taken as it says it is, and tested:** the products (`Multiplies`; `products_are_the_schoolbooks`, `products_by_the_transform`). How many pieces
each length takes, how much longer a product is made than it has to be, and from how many limbs on which way is taken only say how long it takes (`cost`):
the theorems are for all of them.

| here | in the code | as read |
|---|---|---|
| `settle` | `engines/slean-base/src/mag/fft.rs` `settle` | `cae87f85` |
| `settlePast` | `engines/slean-base/src/mag/fft.rs` `settle_past` | `e94f9206` |
| `negateF` | `engines/slean-base/src/mag/fft.rs` `negate` | `0f1288b8` |
| `addF` | `engines/slean-base/src/mag/fft.rs` `add_in` | `0b36a34f` |
| `addF` | `engines/slean-base/src/mag/fft.rs` `add` | `a131babb` |
| `subF` | `engines/slean-base/src/mag/fft.rs` `sub_in` | `e0091432` |
| `subF` | `engines/slean-base/src/mag/fft.rs` `sub` | `232d8041` |
| `shlF`: each limb by the one below it | `engines/slean-base/src/mag/fft.rs` `each` | `6da4b51b` |
| `shlF` | `engines/slean-base/src/mag/fft.rs` `shl` | `9e65651b` |
| `shiftF` | `engines/slean-base/src/mag/fft.rs` `shift` | `0c328bd3` |
| `butterflies`, `forwardF` | `engines/slean-base/src/mag/fft.rs` `forward` | `46ee4219` |
| `unflies`, `backwardF` | `engines/slean-base/src/mag/fft.rs` `backward` | `348bce8f` |
| `limbsF`, `nextMultiple` | `engines/slean-base/src/mag/fft.rs` `limbs` | `98b3ae02` |
| `shapeF`: any `pick` | `engines/slean-base/src/mag/fft.rs` `shape` | `cd0f92eb` |
| `fermatF`, `cutF`, `pointwiseF`, `fftF`, `fftStep` | `engines/slean-base/src/mag/fft.rs` `fermat` | `ebf709d6` |
| `addAround` | `engines/slean-base/src/mag/fft.rs` `add_around` | `20fa8ae0` |
| `fermatF`: `subF` of the halves with a 0 above each | `engines/slean-base/src/mag/fft.rs` `whole` | `f8141961` |
| `restsF` | `engines/slean-base/src/mag/fft.rs` `rests` | `d8cc9287` |
| `wrappedF`, `foldChunks`, `halfF` | `engines/slean-base/src/mag/fft.rs` `wrapped` | `9c1e0802` |
| `leastF` | `engines/slean-base/src/mag/fft.rs` `least` | `794afb2c` |
| `productF`: a `len` of `x` and `y` limbs more than `y`, and no less than `2x` for `x` and `x` | `engines/slean-base/src/mag/fft.rs` `length_for` | `a3d2d5fb` |
| `length`: no less than its `n` | `engines/slean-base/src/mag/fft.rs` `length` | `a52f9737` |
| `productF`, `piecesF` | `engines/slean-base/src/mag/fft.rs` `product_into` | `b1287399` |
-/

namespace BigNumbers

/-- What the values of residues are. -/
def vals (β : Nat) (xs : List (List Nat)) : List Int := xs.map fun x => (value β x : Int)

/-- `forward`'s step: for each `i`, `u + v` and `(u − v)·2^(i·e)`. -/
def butterflies (w e : Nat) : (i : Nat) → List (List Nat) → List (List Nat) → List (List Nat) × List (List Nat)
  | i, u :: us, v :: vs =>
    let r := butterflies w e (i + 1) us vs
    let t := subF (2 ^ w) u v
    (addF (2 ^ w) u v :: r.1, (if i = 0 then t else shiftF w t (i * e)) :: r.2)
  | _, _, _ => ([], [])

/-- `forward`, for `2^k` numbers: a step, and then each half by `2e`. -/
def forwardF (w e : Nat) : (k : Nat) → List (List Nat) → List (List Nat)
  | 0, xs => xs
  | k + 1, xs =>
    let b := butterflies w e 0 (xs.take (xs.length / 2)) (xs.drop (xs.length / 2))
    forwardF w (2 * e) k b.1 ++ forwardF w (2 * e) k b.2

/-- `backward`'s step: for each `i`, `u ± v`, or `u ∓ t` for `t = v·2^(wn − i·e)`, which is `−v·2^(−i·e)`. -/
def unflies (w n e : Nat) : (i : Nat) → List (List Nat) → List (List Nat) → List (List Nat) × List (List Nat)
  | i, u :: us, v :: vs =>
    let r := unflies w n e (i + 1) us vs
    if i = 0 then (addF (2 ^ w) u v :: r.1, subF (2 ^ w) u v :: r.2)
    else let t := shiftF w v (w * n - i * e); (subF (2 ^ w) u t :: r.1, addF (2 ^ w) u t :: r.2)
  | _, _, _ => ([], [])

/-- `backward`, for `2^k` numbers: each half by `2e`, and then a step. -/
def backwardF (w n e : Nat) : (k : Nat) → List (List Nat) → List (List Nat)
  | 0, xs => xs
  | k + 1, xs =>
    let h := xs.length / 2
    let b := unflies w n e 0 (backwardF w n (2 * e) k (xs.take h)) (backwardF w n (2 * e) k (xs.drop h))
    b.1 ++ b.2

/-- Residues modulo `β^n + 1` that are, one by one, the numbers `X` modulo it. -/
structure Stand (β n : Nat) (xs : List (List Nat)) (X : List Int) : Prop where
  residues : ∀ x ∈ xs, Residue β n x
  length : xs.length = X.length
  same : ∀ i, i < X.length → Same (β ^ n + 1) (value β (xs.getD i [])) (X.getD i 0)

theorem getD_mem {xs : List (List Nat)} {i : Nat} (h : i < xs.length) : xs.getD i [] ∈ xs := by
  simp [List.getD, h]

theorem Stand.cons {β n : Nat} {x : List Nat} {xs : List (List Nat)} {X : Int} {Xs : List Int} (h : Stand β n (x :: xs) (X :: Xs)) :
    Residue β n x ∧ Same (β ^ n + 1) (value β x) X ∧ Stand β n xs Xs := by
  refine ⟨h.residues x (by simp), by simpa using h.same 0 (by simp), ⟨fun y hy => h.residues y (by simp [hy]), by simpa using h.length, ?_⟩⟩
  intro i hi
  simpa using h.same (i + 1) (by simp; omega)

theorem butterflies_right {w n e : Nat} (hw : 2 ≤ w) (n0 : 0 < n) : ∀ (i : Nat) {us vs : List (List Nat)} {U V : List Int},
    Stand (2 ^ w) n us U → Stand (2 ^ w) n vs V → U.length = V.length → (i + U.length) * e ≤ 2 * (w * n) →
    let r := butterflies w e i us vs
    r.1.length = U.length ∧ r.2.length = U.length ∧ (∀ x ∈ r.1, Residue (2 ^ w) n x) ∧ (∀ x ∈ r.2, Residue (2 ^ w) n x)
      ∧ ∀ j, j < U.length → Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (r.1.getD j [])) (U.getD j 0 + V.getD j 0)
        ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (r.2.getD j [])) ((U.getD j 0 - V.getD j 0) * (2 : Int) ^ ((i + j) * e)) := by
  intro i us vs U V hu hv hl he
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  induction us generalizing i vs U V with
  | nil =>
    have : U = [] := List.eq_nil_of_length_eq_zero (by rw [← hu.length]; rfl)
    subst this
    simp [butterflies]
  | cons u us ih =>
    obtain ⟨U0, U', rfl⟩ : ∃ U0 U', U = U0 :: U' := by
      cases U with
      | nil => have := hu.length; simp at this
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨V0, V', rfl⟩ : ∃ V0 V', V = V0 :: V' := by
      cases V with
      | nil => simp at hl
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => have := hv.length; simp at this
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨ru, su, hu'⟩ := hu.cons
    obtain ⟨rv, sv, hv'⟩ := hv.cons
    simp only [List.length_cons] at hl he
    obtain ⟨l1, l2, m1, m2, p⟩ := ih (i + 1) hu' hv' (by omega) (by rw [Nat.add_assoc, Nat.add_comm 1]; exact he)
    simp only [butterflies]
    generalize butterflies w e (i + 1) us vs' = r at *
    obtain ⟨ra, sa⟩ := addF_right hβ ru rv n0
    obtain ⟨rs, ss⟩ := subF_right hβ ru rv n0
    have shifted : Residue (2 ^ w) n (if i = 0 then subF (2 ^ w) u v else shiftF w (subF (2 ^ w) u v) (i * e))
        ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (if i = 0 then subF (2 ^ w) u v else shiftF w (subF (2 ^ w) u v) (i * e)))
          (value (2 ^ w) (subF (2 ^ w) u v) * 2 ^ (i * e)) := by
      split
      · rename_i z
        exact ⟨rs, ⟨0, by rw [z]; simp⟩⟩
      · exact shiftF_right hw rs n0 (s := i * e) (by
          have wn : 0 < w * n := Nat.mul_pos (by omega) n0
          rcases Nat.eq_zero_or_pos e with z | pe
          · subst z; simp; omega
          · have := Nat.mul_lt_mul_of_pos_right (show i < i + (U'.length + 1) by omega) pe
            omega)
    obtain ⟨rh, sh⟩ := shifted
    refine ⟨by simp [l1], by simp [l2], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with e | e
      · rw [e]; exact ra
      · exact m1 x e
    · intro x hx
      rcases List.mem_cons.1 hx with e | e
      · rw [e]; exact rh
      · exact m2 x e
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        exact ⟨sa.trans (su.add sv), sh.trans ((ss.trans (su.sub sv)).mul (Same.refl _ _))⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        have q := p j (by simp at hj; omega)
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact q

theorem Stand.take {β n : Nat} {xs : List (List Nat)} {X : List Int} (h : Stand β n xs X) (m : Nat) : Stand β n (xs.take m) (X.take m) := by
  refine ⟨fun x hx => h.residues x (List.mem_of_mem_take hx), by simp [h.length], ?_⟩
  intro i hi
  simp only [List.length_take] at hi
  have hi' := Nat.lt_min.1 hi
  have := h.same i hi'.2
  simpa [List.getD, List.getElem?_take, hi'.1] using this

theorem Stand.drop {β n : Nat} {xs : List (List Nat)} {X : List Int} (h : Stand β n xs X) (m : Nat) : Stand β n (xs.drop m) (X.drop m) := by
  refine ⟨fun x hx => h.residues x (List.mem_of_mem_drop hx), by simp [h.length], ?_⟩
  intro i hi
  simp at hi
  have := h.same (m + i) (by omega)
  simpa [List.getD, List.getElem?_drop] using this

theorem Stand.append {β n : Nat} {xs ys : List (List Nat)} {X Y : List Int} (h : Stand β n xs X) (g : Stand β n ys Y) :
    Stand β n (xs ++ ys) (X ++ Y) := by
  refine ⟨fun x hx => (List.mem_append.1 hx).elim (h.residues x) (g.residues x), by simp [h.length, g.length], ?_⟩
  intro i hi
  simp only [List.length_append] at hi
  by_cases lo : i < X.length
  · have := h.same i lo
    rw [getD_append_left lo]
    simpa [List.getD, List.getElem?_append_left (show i < xs.length by rw [h.length]; exact lo)] using this
  · have := g.same (i - X.length) (by omega)
    rw [getD_append_right (by omega)]
    simpa [List.getD, List.getElem?_append_right (show xs.length ≤ i by rw [h.length]; omega), h.length] using this

/-- The pieces of a list given by its values: a `Stand` for these. -/
theorem Stand.of {β n : Nat} {xs : List (List Nat)} {X : List Int} (hr : ∀ x ∈ xs, Residue β n x) (hl : xs.length = X.length)
    (hs : ∀ i, i < X.length → Same (β ^ n + 1) (value β (xs.getD i [])) (X.getD i 0)) : Stand β n xs X := ⟨hr, hl, hs⟩

/-- **`forward` computes the transform modulo `β^n + 1`,** by the root `2^e`, of numbers that it's given modulo `β^n + 1`. -/
theorem forwardF_right {w n : Nat} (hw : 2 ≤ w) (n0 : 0 < n) (k : Nat) {e : Nat} {xs : List (List Nat)} {X : List Int}
    (h : Stand (2 ^ w) n xs X) (hl : X.length = 2 ^ k) (he : e * 2 ^ k ≤ 2 * (w * n)) :
    Stand (2 ^ w) n (forwardF w e k xs) (fwdV ((2 : Int) ^ e) k X) := by
  induction k generalizing e xs X with
  | zero => exact h
  | succ k ih =>
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m := ⟨_, rfl⟩
    have K : 2 ^ (k + 1) = 2 * m := by rw [Nat.pow_succ, hm]; omega
    simp only [forwardF, fwdV]
    have xl : xs.length / 2 = m := by rw [h.length, hl, K]; omega
    have Xl : X.length / 2 = m := by rw [hl, K]; omega
    rw [xl]
    simp only [halvesV, Xl]
    have ht := h.take m
    have hd := h.drop m
    have lt : (X.take m).length = m := by simp [hl, K]; omega
    have ld : (X.drop m).length = m := by simp [hl, K]; omega
    have bound : (0 + m) * e ≤ 2 * (w * n) := by
      rw [K] at he
      have : (0 + m) * e ≤ e * (2 * m) := by rw [Nat.zero_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨l1, l2, m1, m2, p⟩ := butterflies_right (e := e) hw n0 0 ht hd (by rw [lt, ld]) (by rw [lt]; exact bound)
    generalize butterflies w e 0 (xs.take m) (xs.drop m) = b at *
    rw [lt] at l1 l2 p
    have s1 : Stand (2 ^ w) n b.1 ((List.range m).map fun i => X.getD i 0 + X.getD (i + m) 0) := by
      refine ⟨m1, by simp [l1], fun i hi => ?_⟩
      simp at hi
      rw [getD_range_map _ hi]
      have := (p i hi).1
      simpa [List.getD, List.getElem?_take, List.getElem?_drop, hi, Nat.add_comm m i] using this
    have s2 : Stand (2 ^ w) n b.2 ((List.range m).map fun i => (X.getD i 0 - X.getD (i + m) 0) * ((2 : Int) ^ e) ^ i) := by
      refine ⟨m2, by simp [l2], fun i hi => ?_⟩
      simp at hi
      rw [getD_range_map _ hi]
      have := (p i hi).2
      rw [← Int.pow_mul, Nat.mul_comm e i]
      simpa [List.getD, List.getElem?_take, List.getElem?_drop, hi, Nat.add_comm m i] using this
    have sq : (2 : Int) ^ e * 2 ^ e = 2 ^ (2 * e) := by rw [← Int.pow_add]; congr 1; omega
    rw [sq]
    have he' : 2 * e * 2 ^ k ≤ 2 * (w * n) := by rw [K] at he; rw [hm]; grind
    exact (ih s1 (by simp [hm]) he').append (ih s2 (by simp [hm]) he')

theorem unflies_right {w n e : Nat} (hw : 2 ≤ w) (n0 : 0 < n) {ι : Int} (hι : Same ((2 ^ w) ^ n + 1) (ι * 2 ^ e) 1) :
    ∀ (i : Nat) {us vs : List (List Nat)} {U V : List Int},
    Stand (2 ^ w) n us U → Stand (2 ^ w) n vs V → U.length = V.length → (i + U.length) * e ≤ w * n →
    let r := unflies w n e i us vs
    r.1.length = U.length ∧ r.2.length = U.length ∧ (∀ x ∈ r.1, Residue (2 ^ w) n x) ∧ (∀ x ∈ r.2, Residue (2 ^ w) n x)
      ∧ ∀ j, j < U.length → Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (r.1.getD j [])) (U.getD j 0 + ι ^ (i + j) * V.getD j 0)
        ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (r.2.getD j [])) (U.getD j 0 - ι ^ (i + j) * V.getD j 0) := by
  intro i us vs U V hu hv hl he
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  -- `ι^j` is `−2^(wn − j·e)`
  have root (j : Nat) (hj : j * e ≤ w * n) : Same ((2 ^ w) ^ n + 1) (ι ^ j) (-(2 : Int) ^ (w * n - j * e)) := by
    have a : Same ((2 ^ w) ^ n + 1) ((2 : Int) ^ (w * n - j * e) * (ι * 2 ^ e) ^ j) ((2 : Int) ^ (w * n - j * e) * 1 ^ j) :=
      (Same.refl _ _).mul (hι.pow j)
    have b : (2 : Int) ^ (w * n - j * e) * (ι * 2 ^ e) ^ j = ι ^ j * ((2 ^ w) ^ n : Nat) := by
      rw [Int.mul_pow, ← Int.pow_mul]; push_cast; rw [← Int.pow_mul]
      have : (2 : Int) ^ (w * n - j * e) * (ι ^ j * 2 ^ (e * j)) = ι ^ j * (2 ^ (w * n - j * e) * 2 ^ (e * j)) := by grind
      rw [this, ← Int.pow_add]; congr 2; rw [Nat.mul_comm e j]; omega
    rw [b, one_pow, Int.mul_one] at a
    have c := (Same.refl ((2 ^ w) ^ n + 1) (ι ^ j)).mul (power_is_minus_one (2 ^ w) n)
    exact (c.symm.trans a).neg.trans ⟨0, by grind⟩ |>.symm.trans ⟨0, by grind⟩ |>.symm
  induction us generalizing i vs U V with
  | nil =>
    have : U = [] := List.eq_nil_of_length_eq_zero (by rw [← hu.length]; rfl)
    subst this
    simp [unflies]
  | cons u us ih =>
    obtain ⟨U0, U', rfl⟩ : ∃ U0 U', U = U0 :: U' := by
      cases U with
      | nil => have := hu.length; simp at this
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨V0, V', rfl⟩ : ∃ V0 V', V = V0 :: V' := by
      cases V with
      | nil => simp at hl
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => have := hv.length; simp at this
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨ru, su, hu'⟩ := hu.cons
    obtain ⟨rv, sv, hv'⟩ := hv.cons
    simp only [List.length_cons] at hl he
    obtain ⟨l1, l2, m1, m2, p⟩ := ih (i + 1) hu' hv' (by omega) (by rw [Nat.add_assoc, Nat.add_comm 1]; exact he)
    simp only [unflies]
    generalize unflies w n e (i + 1) us vs' = r at *
    -- the head
    have head : ∃ x y : List Nat, (if i = 0 then (addF (2 ^ w) u v :: r.1, subF (2 ^ w) u v :: r.2)
        else (subF (2 ^ w) u (shiftF w v (w * n - i * e)) :: r.1, addF (2 ^ w) u (shiftF w v (w * n - i * e)) :: r.2)) = (x :: r.1, y :: r.2)
        ∧ Residue (2 ^ w) n x ∧ Residue (2 ^ w) n y ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) x) (U0 + ι ^ i * V0)
        ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) y) (U0 - ι ^ i * V0) := by
      split
      · rename_i z
        subst z
        obtain ⟨ra, sa⟩ := addF_right hβ ru rv n0
        obtain ⟨rs, ss⟩ := subF_right hβ ru rv n0
        exact ⟨_, _, rfl, ra, rs, sa.trans ((su.add sv).trans ⟨0, by simp⟩), ss.trans ((su.sub sv).trans ⟨0, by simp⟩)⟩
      · rename_i z
        have ie : i * e ≤ w * n := by
          have : i * e ≤ (i + (U'.length + 1)) * e := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨rt, st⟩ := shiftF_right hw rv n0 (s := w * n - i * e) (by have : 0 < w * n := Nat.mul_pos (by omega) n0; omega)
        obtain ⟨ra, sa⟩ := subF_right hβ ru rt n0
        obtain ⟨rs, ss⟩ := addF_right hβ ru rt n0
        have t : Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (shiftF w v (w * n - i * e))) (-(ι ^ i * V0)) := by
          have r2 : Same ((2 ^ w) ^ n + 1) ((2 : Int) ^ (w * n - i * e)) (-ι ^ i) :=
            Same.trans ⟨0, by simp⟩ (root i ie).neg.symm
          exact st.trans ((sv.mul r2).trans ⟨0, by grind⟩)
        exact ⟨_, _, rfl, ra, rs, sa.trans ((su.sub t).trans ⟨0, by grind⟩), ss.trans ((su.add t).trans ⟨0, by grind⟩)⟩
    obtain ⟨x, y, ex, rx, ry, sx, sy⟩ := head
    rw [ex]
    refine ⟨by simp [l1], by simp [l2], ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with e | e
      · rw [e]; exact rx
      · exact m1 z e
    · intro z hz
      rcases List.mem_cons.1 hz with e | e
      · rw [e]; exact ry
      · exact m2 z e
    · intro j hj
      cases j with
      | zero => simp only [List.getD_cons_zero, Nat.add_zero]; exact ⟨sx, sy⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        have q := p j (by simp at hj; omega)
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact q

/-- **`backward` computes the way back modulo `β^n + 1`,** by `ι` with `ι·2^e` 1 there, of numbers that it's given modulo `β^n + 1`. -/
theorem backwardF_right {w n : Nat} (hw : 2 ≤ w) (n0 : 0 < n) (k : Nat) {e : Nat} {ι : Int} (hι : Same ((2 ^ w) ^ n + 1) (ι * 2 ^ e) 1)
    {xs : List (List Nat)} {X : List Int} (h : Stand (2 ^ w) n xs X) (hl : X.length = 2 ^ k) (he : e * 2 ^ k ≤ 2 * (w * n)) :
    Stand (2 ^ w) n (backwardF w n e k xs) (bwdV ι k X) := by
  induction k generalizing e ι xs X with
  | zero => exact h
  | succ k ih =>
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m := ⟨_, rfl⟩
    have K : 2 ^ (k + 1) = 2 * m := by rw [Nat.pow_succ, hm]; omega
    simp only [backwardF, bwdV]
    have xl : xs.length / 2 = m := by rw [h.length, hl, K]; omega
    have Xl : X.length / 2 = m := by rw [hl, K]; omega
    rw [xl, Xl]
    have he' : 2 * e * 2 ^ k ≤ 2 * (w * n) := by rw [K] at he; rw [hm]; grind
    have hι2 : Same ((2 ^ w) ^ n + 1) (ι * ι * 2 ^ (2 * e)) 1 := by
      have := hι.mul hι
      refine Same.trans ⟨0, ?_⟩ (this.trans ⟨0, by simp⟩)
      rw [show 2 * e = e + e by omega, Int.pow_add]; grind
    have lt : (X.take m).length = 2 ^ k := by simp [hl, K, hm]; omega
    have ld : (X.drop m).length = 2 ^ k := by simp [hl, K, hm]; omega
    have P := ih hι2 (h.take m) lt he'
    have Q := ih hι2 (h.drop m) ld he'
    have lP := bwdV_length (ι * ι) k lt
    have lQ := bwdV_length (ι * ι) k ld
    rw [hm] at lP lQ
    have bound : (0 + m) * e ≤ w * n := by
      rw [K] at he
      have : (0 + m) * e * 2 = e * (2 * m) := by grind
      omega
    obtain ⟨l1, l2, m1, m2, p⟩ := unflies_right hw n0 hι 0 P Q (by rw [lP, lQ]) (by rw [lP]; exact bound)
    generalize unflies w n e 0 (backwardF w n (2 * e) k (xs.take m)) (backwardF w n (2 * e) k (xs.drop m)) = b at *
    rw [lP] at l1 l2 p
    generalize bwdV (ι * ι) k (X.take m) = PP at *
    generalize bwdV (ι * ι) k (X.drop m) = QQ at *
    refine Stand.append ⟨m1, by simp [l1], fun i hi => ?_⟩ ⟨m2, by simp [l2], fun i hi => ?_⟩
    · simp at hi
      rw [getD_range_map _ hi]
      have := (p i hi).1
      simpa using this
    · simp at hi
      rw [getD_range_map _ hi]
      have := (p i hi).2
      simpa using this

/-! ## A product modulo `β^n + 1` -/

/-- What's asked of the shapes: `k` with `2^k` dividing `n` and `w·m`, and room in `w·m` bits for `2^k` times the product of two pieces. -/
def Shapes (w : Nat) (sh : Nat → Option (Nat × Nat)) : Prop :=
  ∀ n k m, sh n = some (k, m) → 2 ^ k ∣ n ∧ 2 ^ k ∣ w * m ∧ k + 2 * w * (n / 2 ^ k) ≤ w * m ∧ m < n ∧ 1 ≤ k ∧ k + 1 < w

/-- `add_around`: `r ± c·β^pos` modulo `β^n + 1` for the `n` limbs `r`, and what's above `β^n` that comes back: the parts of `c` past `β^n` count negative. -/
def addAround (β : Nat) (r : List Nat) (pos : Nat) (c : List Nat) (less : Bool) : List Nat × Int :=
  let n := r.length
  let low := c.take (n - pos)
  let high := c.drop (n - pos)
  let sign : Int := if less then -1 else 1
  let x := if less then difference β (r.drop pos) low else sum β (r.drop pos) low
  let r := r.take pos ++ x.1
  let top := sign * x.2.toNat
  if high = [] then (r, top)
  else
    let y := if less then sum β r high else difference β r high
    (y.1, top - sign * y.2.toNat)

theorem addAround_low {vr1 vt vx vd vlow vr vc P Q c1 sgn : Int} (hr1 : vr1 = vt + P * vx) (hx : vx = vd + sgn * vlow - sgn * (Q * c1))
    (hr : vr = vt + P * vd) (hc : vc = vlow) : vr1 - sgn * c1 = vr + sgn * (vc * P) + (P * Q + 1) * (-(sgn * c1)) := by
  subst hr1 hx hr hc; grind

theorem addAround_high {vy vr1 vt vx vd vlow vhigh vr vc P Q c1 c2 sgn : Int} (hy : vy = vr1 - sgn * vhigh + sgn * (P * Q * c2)) (hr1 : vr1 = vt + P * vx)
    (hx : vx = vd + sgn * vlow - sgn * (Q * c1)) (hr : vr = vt + P * vd) (hc : vc = vlow + Q * vhigh) :
    vy - (sgn * c1 - sgn * c2) = vr + sgn * (vc * P) + (P * Q + 1) * (-(sgn * vhigh) - sgn * c1 + sgn * c2) := by
  subst hy hr1 hx hr hc; grind

theorem addAround_right {β : Nat} (hβ : 1 < β) {r c : List Nat} {pos : Nat} (hr : Limbs β r) (hc : Limbs β c) (h : pos < r.length)
    (hh : c.length - (r.length - pos) ≤ r.length) (less : Bool) :
    let x := addAround β r pos c less
    Same (β ^ r.length + 1) (value β x.1 - x.2) (value β r + (if less then -1 else 1) * ((value β c * β ^ pos : Nat) : Int))
      ∧ x.1.length = r.length ∧ Limbs β x.1 := by
  simp only [addAround]
  generalize hn : r.length = n at *
  have cr := value_take_drop (β := β) r pos
  have ltk : (r.take pos).length = pos := by simp; omega
  have ld : (r.drop pos).length = n - pos := by simp; omega
  rw [ltk] at cr
  have cc := value_take_drop (β := β) c (n - pos)
  have lc : (c.take (n - pos)).length ≤ n - pos := by simp; omega
  have pn : β ^ n = β ^ pos * β ^ (n - pos) := by rw [← Nat.pow_add]; congr 1; omega
  -- the low part, into the limbs from `pos` on
  obtain ⟨x, ex, vx, lx, mx⟩ : ∃ x : List Nat × Bool, (if less then difference β (r.drop pos) (c.take (n - pos)) else sum β (r.drop pos) (c.take (n - pos))) = x
      ∧ (value β x.1 : Int) = value β (r.drop pos) + (if less then -1 else 1) * value β (c.take (n - pos)) - (if less then -1 else 1) * (β ^ (n - pos) * x.2.toNat : Nat)
      ∧ x.1.length = n - pos ∧ Limbs β x.1 := by
    refine ⟨_, rfl, ?_⟩
    cases less
    · obtain ⟨v, l, m⟩ := sum_right hβ (show (c.take (n - pos)).length ≤ (r.drop pos).length by omega) (hr.drop _) (hc.take _)
      rw [ld] at v l
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨by omega, l, m⟩
    · obtain ⟨v, l, m⟩ := difference_right hβ (show (c.take (n - pos)).length ≤ (r.drop pos).length by omega) (hr.drop _) (hc.take _)
      rw [ld] at v l
      simp only [ite_true]
      exact ⟨by omega, l, m⟩
  rw [ex]
  have l1 : (r.take pos ++ x.1).length = n := by simp [lx]; omega
  have m1 : Limbs β (r.take pos ++ x.1) := Limbs.append.2 ⟨hr.take _, mx⟩
  have v1 : value β (r.take pos ++ x.1) = value β (r.take pos) + β ^ pos * value β x.1 := by rw [value_append, ltk]
  have sgnE : ((if less then -1 else 1 : Int)) * (x.2.toNat : Int) = (if less then -(x.2.toNat : Int) else x.2.toNat) := by cases less <;> simp
  have vx' : (value β x.1 : Int) = value β (r.drop pos) + (if less then -1 else 1) * value β (c.take (n - pos))
      - (if less then -1 else 1) * ((β ^ (n - pos) : Nat) * (x.2.toNat : Int)) := by rw [vx]; push_cast; rfl
  have cr' : (value β r : Int) = value β (r.take pos) + (β ^ pos : Nat) * value β (r.drop pos) := by exact_mod_cast cr
  have v1' : (value β (r.take pos ++ x.1) : Int) = value β (r.take pos) + (β ^ pos : Nat) * value β x.1 := by exact_mod_cast v1
  have pn' : ((β ^ n : Nat) : Int) = (β ^ pos : Nat) * (β ^ (n - pos) : Nat) := by exact_mod_cast pn
  split
  · rename_i hi
    have : c.length ≤ n - pos := by
      have := List.length_drop (l := c) (i := n - pos); rw [hi] at this; simp at this; omega
    rw [List.take_of_length_le this] at vx'
    refine ⟨⟨-((if less then -1 else 1 : Int) * x.2.toNat), ?_⟩, l1, m1⟩
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, pn']
    exact addAround_low v1' vx' cr' rfl
  · rename_i hi
    have lk : (c.take (n - pos)).length = n - pos := by
      have : c.drop (n - pos) ≠ [] := hi
      simp at this ⊢; omega
    rw [lk] at cc
    have cc' : (value β c : Int) = value β (c.take (n - pos)) + (β ^ (n - pos) : Nat) * value β (c.drop (n - pos)) := by exact_mod_cast cc
    obtain ⟨y, ey, vy, ly, my⟩ : ∃ y : List Nat × Bool, (if less then sum β (r.take pos ++ x.1) (c.drop (n - pos)) else difference β (r.take pos ++ x.1) (c.drop (n - pos))) = y
        ∧ (value β y.1 : Int) = value β (r.take pos ++ x.1) - (if less then -1 else 1) * value β (c.drop (n - pos))
          + (if less then -1 else 1) * ((β ^ pos : Nat) * (β ^ (n - pos) : Nat) * (y.2.toNat : Int))
        ∧ y.1.length = n ∧ Limbs β y.1 := by
      refine ⟨_, rfl, ?_⟩
      have hl : (c.drop (n - pos)).length ≤ (r.take pos ++ x.1).length := by simp [lx]; omega
      cases less
      · obtain ⟨v, l, m⟩ := difference_right hβ hl m1 (hc.drop _)
        rw [l1] at v l
        simp only [Bool.false_eq_true, ite_false]
        generalize difference β (r.take pos ++ x.1) (c.drop (n - pos)) = z at *
        refine ⟨?_, l, m⟩
        rw [← pn']
        have : (value β z.1 + value β (c.drop (n - pos)) : Int) = value β (r.take pos ++ x.1) + (β ^ n : Nat) * z.2.toNat := by exact_mod_cast v
        omega
      · obtain ⟨v, l, m⟩ := sum_right hβ hl m1 (hc.drop _)
        rw [l1] at v l
        simp only [ite_true]
        generalize sum β (r.take pos ++ x.1) (c.drop (n - pos)) = z at *
        refine ⟨?_, l, m⟩
        rw [← pn']
        have : (value β z.1 + (β ^ n : Nat) * z.2.toNat : Int) = value β (r.take pos ++ x.1) + value β (c.drop (n - pos)) := by exact_mod_cast v
        omega
    rw [ey]
    refine ⟨⟨-((if less then -1 else 1 : Int) * value β (c.drop (n - pos))) - (if less then -1 else 1 : Int) * x.2.toNat
      + (if less then -1 else 1 : Int) * y.2.toNat, ?_⟩, ly, my⟩
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, pn']
    have e := addAround_high (sgn := (if less then -1 else 1 : Int)) (c1 := x.2.toNat) (c2 := y.2.toNat) vy v1' vx' cr' cc'
    rw [← e]

/-- `fermat`'s last loop, for the coefficient `l` and the number `u` that the way back made of it: without `θ^l` and divided by `2^k`, which is a
shift; the least number that's that modulo `β^m + 1`, as `t` stands for one above `(K − 1 − l)·β^(2M)`; and it, added in its place. -/
def fftStep (w k m piece theta : Nat) (acc : List Nat × Int) (iu : Nat × List Nat) : List Nat × Int :=
  let size := 2 * piece + 1
  let t := shiftF w iu.2 ((3 * w * m - k - iu.1 * theta) % (2 * w * m))
  if t.all (· = 0) then acc else
  let above := (t.drop size).any (· ≠ 0) || decide (2 ^ k - 1 - iu.1 ≤ t.getD (size - 1) 0)
  let c := if above then (sum (2 ^ w) ((t.take size).map (2 ^ w - 1 - ·)) [2]).1 else t.take size
  let r := addAround (2 ^ w) acc.1 (iu.1 * piece) c (!above)
  (r.1, acc.2 + r.2)

/-- `fermat`'s pieces of `x`, `piece` limbs each, with zeros above to `m + 1` limbs, each times `θ^i` (`θ = 2^theta`), transformed by `2^e`. -/
def cutF (w k m piece theta e : Nat) (x : List Nat) : List (List Nat) :=
  forwardF w e k ((List.range (2 ^ k)).map fun i => shiftF w (((x.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0) (i * theta))

/-- `fermat`'s products of the transforms by `pt`: squares, or products with those of `y`. -/
def pointwiseF (pt : List Nat → Option (List Nat) → List Nat) (u : List (List Nat)) : Option (List (List Nat)) → List (List Nat)
  | none => u.map fun u => pt u none
  | some v => List.zipWith (fun u v => pt u (some v)) u v

/-- `fermat`'s transform: the pieces of `x` and `y`, each times `θ^i`, transformed, their products by `pt`, the way back, and each coefficient of the
product, without `θ^i` and divided by `2^k`, as a number, added in its place. -/
def fftF (w k m : Nat) (pt : List Nat → Option (List Nat) → List Nat) (x : List Nat) (y : Option (List Nat)) : List Nat :=
  let n := x.length - 1
  let count := 2 ^ k
  let piece := n / count
  let theta := w * m / count
  let e := 2 * w * m / count
  let p := pointwiseF pt (cutF w k m piece theta e x) (y.map (cutF w k m piece theta e))
  let b := backwardF w m e k p
  let r := ((List.range count).zip b).foldl (fftStep w k m piece theta) (List.replicate n 0, 0)
  settle (2 ^ w) r.1 r.2

/-- `fermat`, for `β = 2^w`: `x·y` modulo `β^n + 1`, or `x²` without `y`; `whole` where `sh` gives no shape. -/
def fermatF (w : Nat) (sh : Nat → Option (Nat × Nat)) (mul : List Nat → List Nat → List Nat) : (fuel : Nat) → List Nat → Option (List Nat) → List Nat
  | 0, x, _ => x
  | fuel + 1, x, y =>
    let n := x.length - 1
    if (x.getD n 0 != 0) || (match y with | some y => y.getD n 0 != 0 | none => false) then
      match y with
      | some y => if x.getD n 0 ≠ 0 then negateF (2 ^ w) y else negateF (2 ^ w) x
      | none => 1 :: List.replicate n 0
    else match sh n with
    | none =>
      let p := mul (x.take n) ((y.getD x).take n)
      subF (2 ^ w) (p.take n ++ [0]) (p.drop n ++ [0])
    | some (k, m) => fftF w k m (fermatF w sh mul fuel) x y

/-- The pieces of a number of `K·M` limbs, `M` at a time. -/
theorem value_pieces {β M : Nat} (K : Nat) {xs : List Nat} (h : xs.length = K * M) :
    (value β xs : Int) = sumUp K (fun i => (value β ((xs.drop (i * M)).take M) : Int) * ((β ^ M : Nat) : Int) ^ i) := by
  induction K generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp [value, sumUp]
  | succ K ih =>
    have cut := value_take_drop (β := β) xs M
    have lt : (xs.take M).length = M := by simp; rw [h, Nat.succ_mul]; omega
    rw [lt] at cut
    have ih := ih (xs := xs.drop M) (by simp [h, Nat.succ_mul])
    rw [show K + 1 = 1 + K by omega, sumUp_split]
    simp only [sumUp, Nat.zero_mul, List.drop_zero, Int.pow_zero, Int.mul_one, Int.zero_add]
    have e : sumUp K (fun i => (value β ((xs.drop ((1 + i) * M)).take M) : Int) * ((β ^ M : Nat) : Int) ^ (1 + i))
        = ((β ^ M : Nat) : Int) * sumUp K (fun i => (value β (((xs.drop M).drop (i * M)).take M) : Int) * ((β ^ M : Nat) : Int) ^ i) := by
      rw [← sumUp_mul]; apply sumUp_congr; intro i _
      rw [List.drop_drop, show M + i * M = (1 + i) * M by rw [Nat.add_mul, Nat.one_mul], Int.pow_add, Int.pow_one]; grind
    rw [e, ← ih, cut]; push_cast; rfl

/-- What `fft`'s test of a coefficient's limbs says: whether it's `c·β^s` or more, for a `c` below `β`. -/
theorem above_test {β : Nat} (hβ : 1 < β) {t : List Nat} (ht : Limbs β t) {s c : Nat} (hs : s < t.length) (hc : c < β) :
    ((t.drop (s + 1)).any (· ≠ 0) || decide (c ≤ t.getD s 0)) = true ↔ c * β ^ s ≤ value β t := by
  have cut := value_take_drop (β := β) t s
  have lt : (t.take s).length = s := by simp; omega
  rw [lt] at cut
  have d : t.drop s = t.getD s 0 :: t.drop (s + 1) := by
    rw [List.drop_eq_getElem_cons hs, List.getD, List.getElem?_eq_getElem hs]; rfl
  rw [d] at cut
  simp only [value] at cut
  have vt := value_lt (ht.take s)
  rw [lt] at vt
  have P0 : 0 < β ^ s := Nat.pow_pos (by omega)
  generalize t.getD s 0 = x at *
  by_cases z : value β (t.drop (s + 1)) = 0
  · have none : (t.drop (s + 1)).any (· ≠ 0) = false := by
      rw [List.any_eq_false]; intro y hy; have := value_zero_mem (by omega) z hy; simp [this]
    rw [none]
    rw [z, Nat.mul_zero, Nat.add_zero] at cut
    simp only [Bool.false_or, decide_eq_true_eq]
    constructor
    · intro h; have := Nat.mul_le_mul_left (β ^ s) h; rw [Nat.mul_comm c]; omega
    · intro h; apply Decidable.byContradiction; intro g
      have : β ^ s * (x + 1) ≤ β ^ s * c := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ, Nat.mul_comm (β ^ s) c] at this; omega
  · have some : (t.drop (s + 1)).any (· ≠ 0) = true := by
      apply Decidable.byContradiction; intro g
      simp only [Bool.not_eq_true, List.any_eq_false, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Decidable.not_not] at g
      exact z (value_of_zeros g)
    rw [some, Bool.true_or]
    simp only [true_iff]
    have : β ^ s * β ≤ β ^ s * (x + β * value β (t.drop (s + 1))) := Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul_left β (Nat.one_le_iff_ne_zero.2 z); omega)
    have : c * β ^ s ≤ β ^ s * β := by rw [Nat.mul_comm c]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- `2^(3wm − k − lθ mod 2wm)` undoes `2^k·θ^l`, but for a sign, modulo `β^m + 1`. -/
theorem unweight {w m k l theta : Nat} (h : k + l * theta ≤ 2 * (w * m)) (m0 : 0 < w * m) :
    Same ((2 ^ w) ^ m + 1) ((2 : Int) ^ k * ((2 : Int) ^ theta) ^ l * 2 ^ ((3 * (w * m) - k - l * theta) % (2 * (w * m)))) (-1) := by
  have minus : Same ((2 ^ w) ^ m + 1) ((2 : Int) ^ (w * m)) (-1) := by
    have := power_is_minus_one (2 ^ w) m
    have e : (((2 ^ w) ^ m : Nat) : Int) = (2 : Int) ^ (w * m) := by push_cast; rw [← Int.pow_mul]
    rwa [e] at this
  rw [← Int.pow_mul, ← Int.pow_add, ← Int.pow_add]
  generalize w * m = W at *
  by_cases big : 2 * W ≤ 3 * W - k - l * theta
  · rw [mod_once big (by omega)]
    rw [show k + theta * l + (3 * W - k - l * theta - 2 * W) = W by rw [Nat.mul_comm theta l]; omega]
    exact minus
  · rw [Nat.mod_eq_of_lt (by omega)]
    rw [show k + theta * l + (3 * W - k - l * theta) = W + W + W by rw [Nat.mul_comm theta l]; omega, Int.pow_add, Int.pow_add]
    exact ((minus.mul minus).mul minus).trans ⟨0, by simp⟩

/-- The coefficient from the complement of the lowest limbs of `β^m + 1 − v`, and 2. -/
theorem fold_back {S R a d b v x : Nat} {c : Bool} (hS : 1 < S) (tv : a + S * d + v = S * R + 1) (cv : b + a + 1 = S)
    (sv : x + S * c.toNat = b + 2) (vc : x < S) (vS : v < S) : x = v := by
  have r1 : R < d + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := S)
    rw [Nat.mul_add, Nat.mul_two]; omega
  have r2 : d ≤ R := by
    apply Decidable.byContradiction; intro g
    have := Nat.mul_le_mul_left S (show R + 1 ≤ d by omega)
    rw [Nat.mul_succ] at this; omega
  rcases (show R = d ∨ R = d + 1 by omega) with e | e <;> subst e
  · cases c <;> simp at sv <;> omega
  · rw [Nat.mul_succ] at tv
    cases c <;> simp at sv <;> omega

/-- **A step of `fermat`'s last loop adds the coefficient in its place,** where the way back made `2^k·θ^l` times it modulo `β^m + 1`. -/
theorem fftStep_right {w k m piece n : Nat} (hw : 2 ≤ w) (hk : k < w) (hk1 : 1 ≤ k) (hn : n = 2 ^ k * piece) (p0 : 0 < piece) (hm : 2 * piece < m)
    (room : k + 2 * w * piece ≤ w * m) {theta : Nat} (hth : 2 ^ k * theta = w * m) {acc : List Nat × Int} (la : acc.1.length = n)
    (ma : Limbs (2 ^ w) acc.1) {l : Nat} {u : List Nat} (hl : l < 2 ^ k) (hu : Residue (2 ^ w) m u) {N : Int}
    (hN : Same ((2 ^ w) ^ m + 1) (value (2 ^ w) u) ((2 : Int) ^ k * ((2 : Int) ^ theta) ^ l * N))
    (lo : -(((2 ^ k - 1 - l) * (2 ^ w) ^ (2 * piece) : Nat) : Int) < N ∨ 0 ≤ N) (hi : N < (((l + 1) * (2 ^ w) ^ (2 * piece) : Nat) : Int)) :
    let r := fftStep w k m piece theta acc (l, u)
    r.1.length = n ∧ Limbs (2 ^ w) r.1
      ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) r.1 - r.2) (value (2 ^ w) acc.1 - acc.2 + N * (((2 ^ w) ^ (l * piece) : Nat) : Int)) := by
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  have K1 : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  have wm : 0 < w * m := Nat.mul_pos (by omega) (by omega)
  have lth : l * theta + theta ≤ w * m := by
    have : (l + 1) * theta ≤ 2 ^ k * theta := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  simp only [fftStep]
  -- the shift: `−N` modulo `β^m + 1`
  have e3 : 3 * w * m = 3 * (w * m) := Nat.mul_assoc _ _ _
  have e2 : 2 * w * m = 2 * (w * m) := Nat.mul_assoc _ _ _
  rw [e3, e2]
  obtain ⟨rt, st⟩ := shiftF_right hw hu (by omega) (s := (3 * (w * m) - k - l * theta) % (2 * (w * m))) (Nat.mod_lt _ (by omega))
  have tN : Same ((2 ^ w) ^ m + 1) (value (2 ^ w) (shiftF w u ((3 * (w * m) - k - l * theta) % (2 * (w * m))))) (-N) := by
    refine st.trans ((hN.mul (Same.refl _ _)).trans ?_)
    have := (unweight (k := k) (l := l) (theta := theta) (by omega) wm).mul (Same.refl _ N)
    exact Same.trans ⟨0, by grind⟩ (this.trans ⟨0, by grind⟩)
  generalize shiftF w u ((3 * (w * m) - k - l * theta) % (2 * (w * m))) = t at *
  -- the bounds
  obtain ⟨B, hB⟩ : ∃ B, (2 ^ w) ^ (2 * piece) = B := ⟨_, rfl⟩
  rw [hB] at lo hi
  have lo2 : -(((2 ^ k - 1 - l) * B : Nat) : Int) ≤ N := by rcases lo with g | g <;> omega
  have KB : 2 ^ k * B < (2 ^ w) ^ m + 1 := by
    have : 2 ^ k * B ≤ (2 ^ w) ^ m := by
      rw [← hB, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm w (2 * piece)]; grind)
    omega
  have tl := hu.length
  have vt := rt.most
  split
  · -- no limb: the coefficient is 0
    rename_i z
    have t0 : value (2 ^ w) t = 0 := value_of_zeros (by simpa using z)
    rw [t0] at tN
    have : N = 0 := by
      obtain ⟨c, e⟩ := tN
      rcases Int.lt_trichotomy c 0 with g | g | g
      · have : ((2 ^ w) ^ m + 1 : Nat) * c ≤ -(((2 ^ w) ^ m + 1 : Nat) : Int) := by
          have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : Int) ≤ ((2 ^ w) ^ m + 1 : Nat) by omega); omega
        have : (((2 ^ k - 1 - l) * B : Nat) : Int) < ((2 ^ w) ^ m + 1 : Nat) := by
          have : (2 ^ k - 1 - l) * B ≤ 2 ^ k * B := Nat.mul_le_mul_right _ (by omega)
          omega
        push_cast at *; omega
      · subst g; simp at e; omega
      · have : (((2 ^ w) ^ m + 1 : Nat) : Int) ≤ ((2 ^ w) ^ m + 1 : Nat) * c := by
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0 : Int) ≤ ((2 ^ w) ^ m + 1 : Nat) by omega); omega
        have : (((l + 1) * B : Nat) : Int) < ((2 ^ w) ^ m + 1 : Nat) := by
          have : (l + 1) * B ≤ 2 ^ k * B := Nat.mul_le_mul_right _ (by omega)
          omega
        push_cast at *; omega
    subst this
    exact ⟨la, ma, ⟨0, by simp⟩⟩
  · rename_i nz
    rw [show 2 * piece + 1 - 1 = 2 * piece by omega]
    have sl : 2 * piece < t.length := by rw [rt.length]; omega
    have test := above_test (by omega) rt.limbs (s := 2 * piece) (c := 2 ^ k - 1 - l) sl (by omega)
    rw [hB] at test
    have Kβ : (2 ^ w) ^ (2 * piece + 1) = B * 2 ^ w := by rw [Nat.pow_succ, hB]
    have KBs : 2 ^ k * B < (2 ^ w) ^ (2 * piece + 1) := by
      rw [Kβ, Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right K1 (by rw [← hB]; exact Nat.pow_pos (by omega))
    have l1 : (l + 1) * piece ≤ 2 ^ k * piece := Nat.mul_le_mul_right piece (by omega)
    rw [Nat.succ_mul] at l1
    have pos : l * piece < n := by rw [hn]; omega
    have two : 2 * piece ≤ 2 ^ k * piece := Nat.mul_le_mul_right _ (show 2 ≤ 2 ^ k by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk1; simpa using this)
    have fits : (2 * piece + 1) - (n - l * piece) ≤ n := by rw [hn]; omega
    have lB : (l + 1) * B ≤ 2 ^ k * B := Nat.mul_le_mul_right _ (by omega)
    have kB : (2 ^ k - 1 - l) * B + (l + 1) * B ≤ 2 ^ k * B := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have cut := value_take_drop (β := 2 ^ w) t (2 * piece + 1)
    have lt : (t.take (2 * piece + 1)).length = 2 * piece + 1 := by simp; omega
    rw [lt] at cut
    have vtk := value_lt (rt.limbs.take (2 * piece + 1))
    rw [lt] at vtk
    have pm : (2 ^ w) ^ m = (2 ^ w) ^ (2 * piece + 1) * (2 ^ w) ^ (m - (2 * piece + 1)) := by rw [← Nat.pow_add]; congr 1; omega
    have hF := power_is_minus_one (2 ^ w) n
    by_cases sign : 0 < N
    · -- the coefficient is `β^m + 1 − t`
      obtain ⟨v, rfl⟩ : ∃ v : Nat, N = v := ⟨N.toNat, by omega⟩
      have hi' : v < (l + 1) * B := by exact_mod_cast hi
      have vS : v < (2 ^ w) ^ (2 * piece + 1) := by omega
      have tv : value (2 ^ w) t + v = (2 ^ w) ^ m + 1 := by
        have : value (2 ^ w) t = (2 ^ w) ^ m + 1 - v := by
          refine Same.eq (m := (2 ^ w) ^ m + 1) (tN.trans ⟨-1, ?_⟩) (by omega) (by omega)
          have : v ≤ (2 ^ w) ^ m + 1 := by omega
          push_cast [this]; omega
        omega
      have ab : ((t.drop (2 * piece + 1)).any (· ≠ 0) || decide (2 ^ k - 1 - l ≤ t.getD (2 * piece) 0)) = true := by
        rw [test]; omega
      rw [ab]
      simp only [ite_true, Bool.not_true]
      obtain ⟨cv, cm⟩ := value_complement (show 0 < 2 ^ w by omega) (rt.limbs.take (2 * piece + 1))
      rw [lt] at cv
      obtain ⟨o2, w2⟩ := one_limb (β := 2 ^ w) (x := 2) (by omega)
      obtain ⟨sv, sl', sm⟩ := sum_right (show 1 < 2 ^ w by omega) (show [2].length ≤ ((t.take (2 * piece + 1)).map (2 ^ w - 1 - ·)).length by simp; omega) cm o2
      rw [w2] at sv
      simp only [List.length_map, lt] at sv sl'
      generalize sum (2 ^ w) ((t.take (2 * piece + 1)).map (2 ^ w - 1 - ·)) [2] = c at *
      have vc := value_lt sm
      rw [sl'] at vc
      -- `c` is `v`
      have cN : value (2 ^ w) c.1 = v := by
        generalize (2 ^ w) ^ (2 * piece + 1) = S at *
        generalize (2 ^ w) ^ (m - (2 * piece + 1)) = R at *
        generalize value (2 ^ w) (t.take (2 * piece + 1)) = a at *
        generalize value (2 ^ w) (t.drop (2 * piece + 1)) = d at *
        generalize value (2 ^ w) ((t.take (2 * piece + 1)).map (2 ^ w - 1 - ·)) = b at *
        rw [cut] at tv
        rw [pm] at tv
        exact fold_back (S := S) (R := R) (by omega) tv cv sv vc vS
      obtain ⟨ra, la', ma'⟩ := addAround_right (show 1 < 2 ^ w by omega) ma sm (by rw [la]; exact pos) (by rw [la, sl']; omega) false
      refine ⟨la'.trans la, ma', ?_⟩
      rw [la] at ra
      simp only [Bool.false_eq_true, ite_false, Int.one_mul, cN] at ra
      refine Same.trans ⟨0, ?_⟩ ((ra.sub (Same.refl _ acc.2)).trans ⟨0, ?_⟩)
      · omega
      · push_cast; omega
    · -- the coefficient is `−t`
      obtain ⟨v, rfl⟩ : ∃ v : Nat, N = -(v : Int) := ⟨(-N).toNat, by omega⟩
      have lw : v ≤ (2 ^ k - 1 - l) * B := by
        have : (v : Int) ≤ ((2 ^ k - 1 - l) * B : Nat) := by omega
        exact_mod_cast this
      have tv : value (2 ^ w) t = v := by
        refine Same.eq (m := (2 ^ w) ^ m + 1) (tN.trans ⟨0, by simp⟩) (by omega) (by omega)
      have lo' : v < (2 ^ k - 1 - l) * B := by
        rcases lo with g | g
        · have : (v : Int) < ((2 ^ k - 1 - l) * B : Nat) := by omega
          exact_mod_cast this
        · have v0 : v = 0 := by omega
          rw [v0] at tv
          exact absurd (by simpa using fun y hy => value_zero_mem (show 0 < 2 ^ w by omega) tv hy) nz
      have ab : ((t.drop (2 * piece + 1)).any (· ≠ 0) || decide (2 ^ k - 1 - l ≤ t.getD (2 * piece) 0)) = false := by
        apply Decidable.byContradiction; intro g
        simp only [Bool.not_eq_false] at g
        have := test.1 g
        omega
      rw [ab]
      simp only [Bool.false_eq_true, ite_false, Bool.not_false]
      -- all of `t` is in its lowest limbs
      have whole : value (2 ^ w) (t.take (2 * piece + 1)) = v := by
        have : value (2 ^ w) (t.drop (2 * piece + 1)) = 0 := by
          apply Nat.eq_zero_of_not_pos; intro g
          have := Nat.mul_le_mul_left ((2 ^ w) ^ (2 * piece + 1)) (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 g))
          omega
        rw [this, Nat.mul_zero, Nat.add_zero] at cut
        omega
      obtain ⟨ra, la', ma'⟩ := addAround_right (show 1 < 2 ^ w by omega) ma (rt.limbs.take _) (by rw [la]; exact pos) (by rw [la, lt]; omega) true
      refine ⟨la'.trans la, ma', ?_⟩
      rw [la] at ra
      simp only [ite_true, whole] at ra
      refine Same.trans ⟨0, ?_⟩ ((ra.sub (Same.refl _ acc.2)).trans ⟨0, ?_⟩)
      · omega
      · simp only [Int.natCast_mul, Int.neg_mul]; omega

/-- The bounds of a negacyclic convolution's coefficient, of numbers from 0 to `A − 1`: below `(l + 1)·A²`, and above `−(K − 1 − l)·A²` or not
below 0. -/
theorem negcyc_bounds {K l A : Nat} (hl : l < K) {f g : Nat → Int} (hf : ∀ i, i < K → 0 ≤ f i ∧ f i < A) (hg : ∀ i, i < K → 0 ≤ g i ∧ g i < A) :
    (-(((K - 1 - l) * (A * A) : Nat) : Int) < negcyc K f g l ∨ 0 ≤ negcyc K f g l) ∧ negcyc K f g l < (((l + 1) * (A * A) : Nat) : Int) := by
  have A0 : 0 < A := by have := hf 0 (by omega); omega
  obtain ⟨a, ha⟩ : ∃ a : Int, ((A : Int) - 1) * ((A : Int) - 1) = a := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [← ha]; exact Int.mul_nonneg (by omega) (by omega)
  have aA : a < ((A * A : Nat) : Int) := by
    rw [← ha]; push_cast
    have : ((A : Int) - 1) * ((A : Int) - 1) ≤ ((A : Int) - 1) * A := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have : ((A : Int) - 1) * A < A * A := Int.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  -- each term
  have term (i : Nat) (hi : i < K) : 0 ≤ f i * g ((l + K - i) % K) ∧ f i * g ((l + K - i) % K) ≤ a := by
    have h1 := hf i hi
    have h2 := hg ((l + K - i) % K) (Nat.mod_lt _ (by omega))
    constructor
    · exact Int.mul_nonneg h1.1 h2.1
    · rw [← ha]; exact Int.mul_le_mul (by omega) (by omega) h2.1 (by omega)
  -- the partial sums
  have sums (n : Nat) (hn : n ≤ K) :
      -(((n - min n (l + 1) : Nat) : Int) * a) ≤ sumUp n (fun i => f i * g ((l + K - i) % K) * if i ≤ l then 1 else -1)
        ∧ sumUp n (fun i => f i * g ((l + K - i) % K) * if i ≤ l then 1 else -1) ≤ ((min n (l + 1) : Nat) : Int) * a := by
    induction n with
    | zero => simp [sumUp]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨t1, t2⟩ := term n (by omega)
      simp only [sumUp]
      by_cases le : n ≤ l
      · simp only [le, ite_true, Int.mul_one]
        have e1 : n + 1 - min (n + 1) (l + 1) = n - min n (l + 1) := by omega
        have e2 : min (n + 1) (l + 1) = min n (l + 1) + 1 := by omega
        rw [e1, e2]; push_cast
        constructor <;> grind
      · simp only [le, ite_false, Int.mul_neg, Int.mul_one]
        have e1 : n + 1 - min (n + 1) (l + 1) = n - min n (l + 1) + 1 := by omega
        have e2 : min (n + 1) (l + 1) = min n (l + 1) := by omega
        rw [e1, e2]; push_cast
        constructor <;> grind
  obtain ⟨p1, p2⟩ := sums K (Nat.le_refl _)
  simp only [negcyc]
  rw [show min K (l + 1) = l + 1 by omega] at p1 p2
  refine ⟨?_, ?_⟩
  · by_cases z : K - (l + 1) = 0
    · right; rw [z] at p1; simpa using p1
    · left
      have : ((K - (l + 1) : Nat) : Int) * a < ((K - (l + 1) : Nat) : Int) * ((A * A : Nat) : Int) :=
        Int.mul_lt_mul_of_pos_left aA (by omega)
      rw [show K - 1 - l = K - (l + 1) by omega, Int.natCast_mul (K - (l + 1))]
      omega
  · have : ((l + 1 : Nat) : Int) * a < ((l + 1 : Nat) : Int) * ((A * A : Nat) : Int) := Int.mul_lt_mul_of_pos_left aA (by omega)
    rw [Int.natCast_mul (l + 1)]
    omega

theorem sum_zip_range (f : Nat → Int) : ∀ (K : Nat) {b : List (List Nat)}, b.length = K →
    (((List.range K).zip b).map fun q => f q.1).sum = sumUp K f
  | 0, b, h => by simp [sumUp]
  | K + 1, b, h => by
    have hb : b = b.take K ++ [b.getD K []] := by
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      by_cases lt : i < K
      · simp [List.getElem_append_left (show i < (b.take K).length by simp; omega)]
      · have : i = K := by omega
        subst this
        rw [List.getElem_append_right (by simp; omega)]
        simp [List.getD, h1]
    rw [hb, List.range_succ, List.zip_append (by simp; omega)]
    simp only [List.map_append, List.sum_append, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero, sumUp]
    rw [sum_zip_range f K (by simp; omega)]

theorem mem_zip_range {K : Nat} {b : List (List Nat)} (h : b.length = K) {q : Nat × List Nat} (hq : q ∈ (List.range K).zip b) :
    q.1 < K ∧ q.2 = b.getD q.1 [] := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hq
  simp only [List.length_zip, List.length_range] at hi
  rw [← e]
  simp only [List.getElem_zip, List.getElem_range]
  exact ⟨by omega, by simp [List.getD, show i < b.length by omega]⟩

/-- **`fermat`'s last loop adds each coefficient in its place.** -/
theorem fold_right {w k m piece n theta : Nat} (hw : 2 ≤ w) (hk : k < w) (hk1 : 1 ≤ k) (hn : n = 2 ^ k * piece) (p0 : 0 < piece) (hm : 2 * piece < m)
    (room : k + 2 * w * piece ≤ w * m) (hth : 2 ^ k * theta = w * m) {N : Nat → Int}
    (lo : ∀ l, l < 2 ^ k → -(((2 ^ k - 1 - l) * (2 ^ w) ^ (2 * piece) : Nat) : Int) < N l ∨ 0 ≤ N l)
    (hi : ∀ l, l < 2 ^ k → N l < (((l + 1) * (2 ^ w) ^ (2 * piece) : Nat) : Int)) :
    ∀ (L : List (Nat × List Nat)) (acc : List Nat × Int), acc.1.length = n → Limbs (2 ^ w) acc.1 →
    (∀ q ∈ L, q.1 < 2 ^ k ∧ Residue (2 ^ w) m q.2 ∧ Same ((2 ^ w) ^ m + 1) (value (2 ^ w) q.2) ((2 : Int) ^ k * ((2 : Int) ^ theta) ^ q.1 * N q.1)) →
    let r := L.foldl (fftStep w k m piece theta) acc
    r.1.length = n ∧ Limbs (2 ^ w) r.1 ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) r.1 - r.2)
      (value (2 ^ w) acc.1 - acc.2 + (L.map fun q => N q.1 * (((2 ^ w) ^ (q.1 * piece) : Nat) : Int)).sum)
  | [], acc, la, ma, _ => ⟨la, ma, ⟨0, by simp⟩⟩
  | q :: L, acc, la, ma, hL => by
    obtain ⟨q1, q2, q3⟩ := hL q (by simp)
    obtain ⟨l1, m1, s1⟩ := fftStep_right hw hk hk1 hn p0 hm room hth la ma q1 q2 q3 (lo _ q1) (hi _ q1)
    obtain ⟨l2, m2, s2⟩ := fold_right hw hk hk1 hn p0 hm room hth lo hi L _ l1 m1 (fun q h => hL q (by simp [h]))
    refine ⟨l2, m2, s2.trans ((s1.add (Same.refl _ _)).trans ⟨0, ?_⟩)⟩
    simp only [List.map_cons, List.sum_cons]; omega

/-- A piece of `x`, with zeros above it: a residue modulo `β^m + 1`. -/
theorem piece_residue {w m piece : Nat} (hm : piece ≤ m) {x : List Nat} (hx : Limbs (2 ^ w) x) (i : Nat) (hl : i * piece + piece ≤ x.length) :
    Residue (2 ^ w) m (((x.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0)
      ∧ value (2 ^ w) (((x.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0) = value (2 ^ w) ((x.drop (i * piece)).take piece)
      ∧ value (2 ^ w) ((x.drop (i * piece)).take piece) < (2 ^ w) ^ piece := by
  have l : ((x.drop (i * piece)).take piece).length = piece := by simp; omega
  have v := value_lt ((hx.drop (i * piece)).take piece)
  rw [l] at v
  have e : value (2 ^ w) (((x.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0) = value (2 ^ w) ((x.drop (i * piece)).take piece) := by
    rw [value_append, value_zeros]; simp
  refine ⟨⟨by simp [l]; omega, Limbs.append.2 ⟨(hx.drop _).take _, .zeros (Nat.two_pow_pos w) _⟩, ?_⟩, e, v⟩
  rw [e]; exact Nat.le_trans (Nat.le_of_lt v) (Nat.pow_le_pow_right (Nat.two_pow_pos w) hm)

theorem addAround_top (β : Nat) (r : List Nat) (pos : Nat) (c : List Nat) (less : Bool) : -2 ≤ (addAround β r pos c less).2 ∧ (addAround β r pos c less).2 ≤ 2 := by
  simp only [addAround]
  rcases h : (if less = true then difference β (r.drop pos) (c.take (r.length - pos)) else sum β (r.drop pos) (c.take (r.length - pos))) with ⟨x1, x2⟩
  split
  · cases less <;> cases x2 <;> simp
  · rcases h2 : (if less = true then sum β (r.take pos ++ x1) (c.drop (r.length - pos)) else difference β (r.take pos ++ x1) (c.drop (r.length - pos))) with ⟨y1, y2⟩
    cases less <;> cases x2 <;> cases y2 <;> simp

theorem fftStep_top (w k m piece theta : Nat) (acc : List Nat × Int) (iu : Nat × List Nat) :
    acc.2 - 2 ≤ (fftStep w k m piece theta acc iu).2 ∧ (fftStep w k m piece theta acc iu).2 ≤ acc.2 + 2 := by
  simp only [fftStep]
  generalize shiftF w iu.2 ((3 * w * m - k - iu.1 * theta) % (2 * w * m)) = t
  split
  · omega
  · generalize ((t.drop (2 * piece + 1)).any (· ≠ 0) || decide (2 ^ k - 1 - iu.1 ≤ t.getD (2 * piece + 1 - 1) 0)) = ab
    have := addAround_top (2 ^ w) acc.1 (iu.1 * piece) (if ab = true then (sum (2 ^ w) ((t.take (2 * piece + 1)).map (2 ^ w - 1 - ·)) [2]).1 else t.take (2 * piece + 1)) (!ab)
    omega

theorem fold_top (w k m piece theta : Nat) : ∀ (L : List (Nat × List Nat)) (acc : List Nat × Int),
    acc.2 - 2 * L.length ≤ (L.foldl (fftStep w k m piece theta) acc).2 ∧ (L.foldl (fftStep w k m piece theta) acc).2 ≤ acc.2 + 2 * L.length
  | [], acc => by simp
  | q :: L, acc => by
    have := fftStep_top w k m piece theta acc q
    have := fold_top w k m piece theta L (fftStep w k m piece theta acc q)
    simp only [List.foldl_cons, List.length_cons]; push_cast; omega

theorem Stand.square {w m : Nat} {pt : List Nat → Option (List Nat) → List Nat}
    (hpt : ∀ u v, Residue (2 ^ w) m u → (∀ z, v = some z → Residue (2 ^ w) m z) →
      Residue (2 ^ w) m (pt u v) ∧ Same ((2 ^ w) ^ m + 1) (value (2 ^ w) (pt u v)) (value (2 ^ w) u * value (2 ^ w) (v.getD u)))
    {us : List (List Nat)} {U : List Int} (h : Stand (2 ^ w) m us U) :
    Stand (2 ^ w) m (us.map fun u => pt u none) (List.zipWith (· * ·) U U) := by
  refine ⟨fun x hx => ?_, by simp [h.length], fun i hi => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact (hpt u none (h.residues u hu) (by simp)).1
  · simp only [List.length_zipWith, Nat.min_self] at hi
    have hu : i < us.length := by rw [h.length]; exact hi
    have g : (us.map fun u => pt u none).getD i [] = pt (us.getD i []) none := by simp [List.getD, hu]
    rw [g, getD_zipWith hi hi]
    have := (hpt (us.getD i []) none (h.residues _ (getD_mem hu)) (by simp)).2
    simp only [Option.getD_none] at this
    exact this.trans ((h.same i hi).mul (h.same i hi))

theorem Stand.product {w m : Nat} {pt : List Nat → Option (List Nat) → List Nat}
    (hpt : ∀ u v, Residue (2 ^ w) m u → (∀ z, v = some z → Residue (2 ^ w) m z) →
      Residue (2 ^ w) m (pt u v) ∧ Same ((2 ^ w) ^ m + 1) (value (2 ^ w) (pt u v)) (value (2 ^ w) u * value (2 ^ w) (v.getD u)))
    {us vs : List (List Nat)} {U V : List Int} (h : Stand (2 ^ w) m us U) (g : Stand (2 ^ w) m vs V) (l : U.length = V.length) :
    Stand (2 ^ w) m (List.zipWith (fun u v => pt u (some v)) us vs) (List.zipWith (· * ·) U V) := by
  refine ⟨fun x hx => ?_, by simp [h.length, g.length], fun i hi => ?_⟩
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_zipWith] at hj
    rw [← e, List.getElem_zipWith]
    exact (hpt _ _ (h.residues _ (List.getElem_mem _)) (fun z hz => by simp at hz; rw [← hz]; exact g.residues _ (List.getElem_mem _))).1
  · simp only [List.length_zipWith] at hi
    have hu : i < us.length := by rw [h.length]; omega
    have hv : i < vs.length := by rw [g.length]; omega
    have e : (List.zipWith (fun u v => pt u (some v)) us vs).getD i [] = pt (us.getD i []) (some (vs.getD i [])) := by
      rw [List.getD, List.getElem?_eq_getElem (by simp; omega), List.getElem_zipWith]
      simp [List.getD, hu, hv]
    rw [e, getD_zipWith (by omega) (by omega)]
    have := (hpt (us.getD i []) (some (vs.getD i [])) (h.residues _ (getD_mem hu)) (fun z hz => by simp at hz; rw [← hz]; exact g.residues _ (getD_mem hv))).2
    simp only [Option.getD_some] at this
    exact this.trans ((h.same i (by omega)).mul (g.same i (by omega)))

/-- **`fermat`'s transform gives `x·y` modulo `β^n + 1`,** where `pt` gives the products modulo `β^m + 1`. -/
theorem fftF_right {w k m n : Nat} (hw : 2 ≤ w) (hk : k + 1 < w) (hk1 : 1 ≤ k) (hn : 2 ^ k ∣ n) (n0 : 0 < n) (hKm : 2 ^ k ∣ w * m)
    (room : k + 2 * w * (n / 2 ^ k) ≤ w * m) {pt : List Nat → Option (List Nat) → List Nat}
    (hpt : ∀ u v, Residue (2 ^ w) m u → (∀ z, v = some z → Residue (2 ^ w) m z) →
      Residue (2 ^ w) m (pt u v) ∧ Same ((2 ^ w) ^ m + 1) (value (2 ^ w) (pt u v)) (value (2 ^ w) u * value (2 ^ w) (v.getD u)))
    {x : List Nat} (hx : Residue (2 ^ w) n x) (x0 : x.getD n 0 = 0) {y : Option (List Nat)}
    (hy : ∀ z, y = some z → Residue (2 ^ w) n z ∧ z.getD n 0 = 0) :
    Residue (2 ^ w) n (fftF w k m pt x y) ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (fftF w k m pt x y)) (value (2 ^ w) x * value (2 ^ w) (y.getD x)) := by
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  -- the sizes
  obtain ⟨piece, hp⟩ : ∃ p, n / 2 ^ k = p := ⟨_, rfl⟩
  have hnp : n = 2 ^ k * piece := by rw [← hp]; exact (Nat.mul_div_cancel' hn).symm
  obtain ⟨theta, hth⟩ : ∃ t, w * m / 2 ^ k = t := ⟨_, rfl⟩
  have hthK : 2 ^ k * theta = w * m := by rw [← hth]; exact Nat.mul_div_cancel' hKm
  have he : 2 * w * m / 2 ^ k = 2 * theta := by rw [Nat.mul_assoc, Nat.mul_div_assoc _ hKm, hth]
  rw [hp] at room
  have K2 : 2 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk1; simpa using this
  have p0 : 0 < piece := by
    apply Nat.pos_of_ne_zero; intro z; rw [z, Nat.mul_zero] at hnp; omega
  have hm : 2 * piece < m := by
    have : 2 * w * piece < w * m := by omega
    have : w * (2 * piece) < w * m := by rw [← Nat.mul_assoc, Nat.mul_comm w 2]; exact this
    exact Nat.lt_of_mul_lt_mul_left this
  have m0 : 0 < m := by omega
  have xl : x.length - 1 = n := by have := hx.length; omega
  simp only [fftF, xl, hp, hth, he]
  -- the second number
  obtain ⟨z, hz, ez⟩ : ∃ z, y.getD x = z ∧ (Residue (2 ^ w) n z ∧ z.getD n 0 = 0) := by
    cases y with
    | none => exact ⟨x, rfl, hx, x0⟩
    | some z => exact ⟨z, rfl, hy z rfl⟩
  rw [hz]
  -- the pieces, times `θ^i`, as residues
  have pieces (v : List Nat) (hv : Residue (2 ^ w) n v) : Stand (2 ^ w) m ((List.range (2 ^ k)).map fun i =>
      shiftF w (((v.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0) (i * theta))
      ((List.range (2 ^ k)).map fun i => (value (2 ^ w) ((v.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i) := by
    refine ⟨?_, by simp, ?_⟩
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
      simp at hi
      have l : i * piece + piece ≤ v.length := by
        have := Nat.mul_le_mul_right piece (show i + 1 ≤ 2 ^ k by omega); rw [Nat.succ_mul] at this; rw [hv.length]; omega
      exact (shiftF_right hw (piece_residue (w := w) (m := m) (by omega) hv.limbs i l).1 m0 (by
        have := Nat.mul_le_mul_right theta (show i + 1 ≤ 2 ^ k by omega); rw [Nat.succ_mul] at this; omega)).1
    · intro i hi
      simp only [List.length_map, List.length_range] at hi
      have l : i * piece + piece ≤ v.length := by
        have := Nat.mul_le_mul_right piece (show i + 1 ≤ 2 ^ k by omega); rw [Nat.succ_mul] at this; rw [hv.length]; omega
      obtain ⟨r1, e1, _⟩ := piece_residue (w := w) (m := m) (by omega) hv.limbs i l
      obtain ⟨_, s1⟩ := shiftF_right hw r1 m0 (s := i * theta) (by
        have := Nat.mul_le_mul_right theta (show i + 1 ≤ 2 ^ k by omega); rw [Nat.succ_mul] at this; omega)
      have g1 : ((List.range (2 ^ k)).map fun i => shiftF w (((v.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0) (i * theta)).getD i []
          = shiftF w (((v.drop (i * piece)).take piece) ++ List.replicate (m + 1 - piece) 0) (i * theta) := by simp [List.getD, hi]
      rw [g1, getD_range_map _ hi]
      rw [e1] at s1
      refine s1.trans ⟨0, ?_⟩
      rw [← Int.pow_mul, Nat.mul_comm theta i]; simp
  -- their transforms
  have ex : 2 * theta * 2 ^ k ≤ 2 * (w * m) := by rw [Nat.mul_assoc, Nat.mul_comm theta, hthK]; exact Nat.le_refl _
  have cuts (v : List Nat) (hv : Residue (2 ^ w) n v) := forwardF_right hw m0 k (pieces v hv) (by simp) ex
  -- the products
  have pw : Stand (2 ^ w) m (pointwiseF pt (cutF w k m piece theta (2 * theta) x) (y.map (cutF w k m piece theta (2 * theta))))
      (List.zipWith (· * ·) (fwdV ((2 : Int) ^ (2 * theta)) k ((List.range (2 ^ k)).map fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i))
        (fwdV ((2 : Int) ^ (2 * theta)) k ((List.range (2 ^ k)).map fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i))) := by
    cases y with
    | none =>
      simp only [Option.getD_none] at hz; subst hz
      exact (cuts x hx).square hpt
    | some y' =>
      simp only [Option.getD_some] at hz; subst hz
      exact (cuts x hx).product hpt (cuts y' ez.1) (by rw [fwdV_length _ k (by simp), fwdV_length _ k (by simp)])
  generalize pointwiseF pt (cutF w k m piece theta (2 * theta) x) (y.map (cutF w k m piece theta (2 * theta))) = p at *
  -- the way back
  have minus : Same ((2 ^ w) ^ m + 1) ((2 : Int) ^ (w * m)) (-1) := by
    have := power_is_minus_one (2 ^ w) m
    have e : (((2 ^ w) ^ m : Nat) : Int) = (2 : Int) ^ (w * m) := by push_cast; rw [← Int.pow_mul]
    rwa [e] at this
  have tw : theta ≤ w * m := by rw [← hthK]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  have hι : Same ((2 ^ w) ^ m + 1) ((2 : Int) ^ (2 * (w * m) - 2 * theta) * 2 ^ (2 * theta)) 1 := by
    rw [← Int.pow_add, show 2 * (w * m) - 2 * theta + 2 * theta = w * m + w * m by omega, Int.pow_add]
    exact (minus.mul minus).trans ⟨0, by simp⟩
  have lfx := fwdV_length ((2 : Int) ^ (2 * theta)) k (xs := (List.range (2 ^ k)).map fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i) (by simp)
  have lfz := fwdV_length ((2 : Int) ^ (2 * theta)) k (xs := (List.range (2 ^ k)).map fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i) (by simp)
  have bw := backwardF_right hw m0 k hι pw (by simp [lfx, lfz]) ex
  generalize backwardF w m (2 * theta) k p = b at *
  have lb : b.length = 2 ^ k := by rw [bw.length, bwdV_length _ k (by simp [lfx, lfz])]
  -- each coefficient: `2^k·θ^l` times that of the negacyclic convolution of the pieces
  have conv (l : Nat) (hl : l < 2 ^ k) : Same ((2 ^ w) ^ m + 1) (value (2 ^ w) (b.getD l []))
      ((2 : Int) ^ k * ((2 : Int) ^ theta) ^ l * negcyc (2 ^ k) (fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int))
        (fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int)) l) := by
    have s1 := bw.same l (by rw [bwdV_length _ k (by simp [lfx, lfz])]; exact hl)
    have hω : k = 0 ∨ Same ((2 ^ w) ^ m + 1) (((2 : Int) ^ (2 * theta)) ^ 2 ^ (k - 1)) (-1) := by
      right
      have e2 : 2 * theta * 2 ^ (k - 1) = w * m := by
        rw [← hthK]
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [this]; grind
      rw [← Int.pow_mul, e2]
      exact minus
    have s2 := transforms_convolve k hω hι
      (X := (List.range (2 ^ k)).map fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i)
      (Y := (List.range (2 ^ k)).map fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int) * ((2 : Int) ^ theta) ^ i) (by simp) (by simp) hl
    have hθ : Same ((2 ^ w) ^ m + 1) (((2 : Int) ^ theta) ^ 2 ^ k) (-1) := by
      rw [← Int.pow_mul, Nat.mul_comm, hthK]; exact minus
    rw [cyc_congr (fun i hi => getD_range_map _ hi) (fun i hi => getD_range_map _ hi) l] at s2
    have s3 := (twist_right hl hθ (fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int))
      (fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int))).mul_left ((2 : Int) ^ k)
    exact s1.trans (s2.trans (s3.trans ⟨0, by grind⟩))
  -- the bounds of the coefficients
  have lim (v : List Nat) (hv : Residue (2 ^ w) n v) (i : Nat) (hi : i < 2 ^ k) :
      0 ≤ (value (2 ^ w) ((v.drop (i * piece)).take piece) : Int) ∧ (value (2 ^ w) ((v.drop (i * piece)).take piece) : Int) < (((2 ^ w) ^ piece : Nat) : Int) := by
    have l : i * piece + piece ≤ v.length := by
      have := Nat.mul_le_mul_right piece (show i + 1 ≤ 2 ^ k by omega); rw [Nat.succ_mul] at this; rw [hv.length]; omega
    have := (piece_residue (w := w) (m := m) (by omega) hv.limbs i l).2.2
    exact ⟨by omega, by exact_mod_cast this⟩
  have AA : (2 ^ w) ^ piece * (2 ^ w) ^ piece = (2 ^ w) ^ (2 * piece) := by rw [← Nat.pow_add]; congr 1; omega
  have bounds (l : Nat) (hl : l < 2 ^ k) := negcyc_bounds (A := (2 ^ w) ^ piece) hl (lim x hx) (lim z ez.1)
  rw [AA] at bounds
  -- the loop
  obtain ⟨l1, m1, s1⟩ := fold_right hw (by omega) hk1 hnp p0 hm room hthK
    (N := fun l => negcyc (2 ^ k) (fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int))
      (fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int)) l)
    (fun l hl => (bounds l hl).1) (fun l hl => (bounds l hl).2) ((List.range (2 ^ k)).zip b) (List.replicate n 0, 0) (by simp) (.zeros (by omega) _)
    (by
      intro q hq
      obtain ⟨q1, q2⟩ := mem_zip_range lb hq
      refine ⟨q1, ?_, ?_⟩
      · rw [q2]; exact bw.residues _ (getD_mem (by rw [lb]; exact q1))
      · rw [q2]; exact conv q.1 q1)
  have tops := fold_top w k m piece theta ((List.range (2 ^ k)).zip b) (List.replicate n 0, 0)
  simp only [List.length_zip, List.length_range, lb, Nat.min_self] at tops
  generalize ((List.range (2 ^ k)).zip b).foldl (fftStep w k m piece theta) (List.replicate n 0, 0) = r at *
  have sz := sum_zip_range (fun l => negcyc (2 ^ k) (fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int))
      (fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int)) l * (((2 ^ w) ^ (l * piece) : Nat) : Int)) (2 ^ k) lb
  rw [sz] at s1
  have Kw : 2 * 2 ^ k < 2 ^ w := by rw [← Nat.pow_succ']; exact Nat.pow_lt_pow_right (by decide) hk
  obtain ⟨rs, ss⟩ := settle_right (show 1 < 2 ^ w by omega) m1 (by omega) (top := r.2) (by omega)
  rw [l1] at rs ss
  refine ⟨rs, ss.trans (s1.trans ?_)⟩
  -- the product of the two numbers, by their pieces
  have whole (v : List Nat) (hv : Residue (2 ^ w) n v) (v0 : v.getD n 0 = 0) :
      (value (2 ^ w) v : Int) = sumUp (2 ^ k) (fun i => (value (2 ^ w) ((v.drop (i * piece)).take piece) : Int) * (((2 ^ w) ^ piece : Nat) : Int) ^ i) := by
    obtain ⟨cv, lv, _, _, _⟩ := hv.split
    rw [v0, Nat.mul_zero, Nat.add_zero] at cv
    rw [cv, value_pieces (2 ^ k) (by rw [lv, hnp])]
    apply sumUp_congr; intro i hi
    have l : i * piece + piece ≤ n := by
      have := Nat.mul_le_mul_right piece (show i + 1 ≤ 2 ^ k by omega); rw [Nat.succ_mul] at this; omega
    rw [List.drop_take, List.take_take, show min piece (n - i * piece) = piece by omega]
  have xK : Same ((2 ^ w) ^ n + 1) ((((2 ^ w) ^ piece : Nat) : Int) ^ 2 ^ k) (-1) := by
    have e : (((2 ^ w) ^ piece : Nat) : Int) ^ 2 ^ k = (((2 ^ w) ^ n : Nat) : Int) := by
      push_cast; rw [← Int.pow_mul, hnp, Nat.mul_comm]
    rw [e]; exact power_is_minus_one _ _
  have np := negacyclic_product xK (fun i => (value (2 ^ w) ((x.drop (i * piece)).take piece) : Int)) (fun i => (value (2 ^ w) ((z.drop (i * piece)).take piece) : Int))
  rw [whole x hx x0, whole z ez.1 ez.2]
  refine Same.trans ⟨0, ?_⟩ np
  rw [value_zeros, Int.mul_zero, Int.add_zero]
  rw [show ((0 : Nat) : Int) = 0 from rfl, show (List.replicate n 0, (0 : Int)).2 = 0 from rfl, Int.sub_zero, Int.zero_add]
  apply sumUp_congr; intro l _
  rw [Int.mul_comm]; congr 1; push_cast; rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm l piece]

/-- `fermat`'s `whole`: the product, less its higher half. -/
theorem whole_right {w n : Nat} (hw : 2 ≤ w) (n0 : 0 < n) {mul : List Nat → List Nat → List Nat} (hm : Multiplies (2 ^ w) mul) {x z : List Nat}
    (hx : Residue (2 ^ w) n x) (x0 : x.getD n 0 = 0) (hz : Residue (2 ^ w) n z) (z0 : z.getD n 0 = 0) :
    let p := mul (x.take n) (z.take n)
    Residue (2 ^ w) n (subF (2 ^ w) (p.take n ++ [0]) (p.drop n ++ [0]))
      ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (subF (2 ^ w) (p.take n ++ [0]) (p.drop n ++ [0]))) (value (2 ^ w) x * value (2 ^ w) z) := by
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  obtain ⟨cx, lx, mx, _, _⟩ := hx.split
  obtain ⟨cz, lz, mz, _, _⟩ := hz.split
  rw [x0, Nat.mul_zero, Nat.add_zero] at cx
  rw [z0, Nat.mul_zero, Nat.add_zero] at cz
  obtain ⟨pv, pl, pm⟩ := hm (x.take n) (z.take n) mx mz
  rw [lx, lz] at pl
  simp only
  generalize mul (x.take n) (z.take n) = p at *
  have cp := value_take_drop (β := 2 ^ w) p n
  have lt : (p.take n).length = n := by simp; omega
  have ld : (p.drop n).length = n := by simp; omega
  rw [lt] at cp
  have r1 : Residue (2 ^ w) n (p.take n ++ [0]) := ⟨by simp [lt], Limbs.append.2 ⟨pm.take _, Limbs.cons.2 ⟨by omega, .nil⟩⟩, by
    rw [value_snoc]; have := value_lt (pm.take n); rw [lt] at this; omega⟩
  have r2 : Residue (2 ^ w) n (p.drop n ++ [0]) := ⟨by simp [ld], Limbs.append.2 ⟨pm.drop _, Limbs.cons.2 ⟨by omega, .nil⟩⟩, by
    rw [value_snoc]; have := value_lt (pm.drop n); rw [ld] at this; omega⟩
  obtain ⟨r, e⟩ := subF_right hβ r1 r2 n0
  refine ⟨r, e.trans ?_⟩
  simp only [value_snoc, Nat.mul_zero, Nat.add_zero]
  rw [cx, cz, ← Int.natCast_mul, ← pv, cp]
  have := (Same.refl ((2 ^ w) ^ n + 1) (value (2 ^ w) (p.drop n) : Int)).mul (power_is_minus_one (2 ^ w) n)
  refine Same.trans ⟨0, ?_⟩ (((Same.refl _ (value (2 ^ w) (p.take n) : Int)).add this |>.symm).trans ⟨0, ?_⟩)
  · grind
  · push_cast; grind

/-- **`fermat` gives `x·y` modulo `β^n + 1`,** or `x²`, for any shapes that leave room for the pieces' products, and right products. -/
theorem fermatF_right {w : Nat} (hw : 2 ≤ w) {sh : Nat → Option (Nat × Nat)} (hs : Shapes w sh) {mul : List Nat → List Nat → List Nat}
    (hm : Multiplies (2 ^ w) mul) (fuel : Nat) : ∀ {n : Nat}, n < fuel → 0 < n → ∀ {x : List Nat} {y : Option (List Nat)}, Residue (2 ^ w) n x →
    (∀ z, y = some z → Residue (2 ^ w) n z) →
    Residue (2 ^ w) n (fermatF w sh mul fuel x y) ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (fermatF w sh mul fuel x y)) (value (2 ^ w) x * value (2 ^ w) (y.getD x)) := by
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  induction fuel with
  | zero => intro n h; omega
  | succ fuel ih =>
    intro n hf n0 x y hx hy
    have xl : x.length - 1 = n := by have := hx.length; omega
    obtain ⟨cx, lx, mx, tx, zx⟩ := hx.split
    -- the transform, when both tops are 0
    have fft (z : List Nat) (hz : Residue (2 ^ w) n z) (z0 : z.getD n 0 = 0) (x0 : x.getD n 0 = 0) (k m : Nat) (hsh : sh n = some (k, m))
        (hy' : y.getD x = z) (hyz : ∀ z', y = some z' → Residue (2 ^ w) n z' ∧ z'.getD n 0 = 0) :
        Residue (2 ^ w) n (fftF w k m (fermatF w sh mul fuel) x y)
          ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (fftF w k m (fermatF w sh mul fuel) x y)) (value (2 ^ w) x * value (2 ^ w) (y.getD x)) := by
      obtain ⟨hn, hKm, room, mn, hk1, hk⟩ := hs n k m hsh
      have m0 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at room; omega)
      exact fftF_right hw hk hk1 hn n0 hKm room (fun u v hu hv => ih (by omega) m0 hu hv) hx x0 hyz
    cases y with
    | none =>
      simp only [fermatF, xl, Bool.or_false, Option.getD_none]
      split
      · rename_i c
        have t1 : x.getD n 0 = 1 := by simp only [bne_iff_ne, ne_eq] at c; omega
        rw [t1, Nat.mul_one, zx t1, Nat.zero_add] at cx
        refine ⟨⟨by simp, Limbs.cons.2 ⟨by omega, .zeros (by omega) _⟩, ?_⟩, ?_⟩
        · simp only [value, value_zeros, Nat.mul_zero, Nat.add_zero]; exact Nat.one_le_pow _ _ (by omega)
        · simp only [cx, value, value_zeros, Nat.mul_zero, Nat.add_zero]
          have := (power_is_minus_one (2 ^ w) n).mul (power_is_minus_one (2 ^ w) n)
          exact (this.trans ⟨0, by simp⟩).symm
      · rename_i c
        have x0 : x.getD n 0 = 0 := by simp only [bne_iff_ne, ne_eq] at c; omega
        split
        · exact whole_right hw n0 hm hx x0 hx x0
        · rename_i k m hsh
          exact fft x hx x0 x0 k m hsh rfl (by simp)
    | some z =>
      have hz := hy z rfl
      obtain ⟨cz, lz, mz, tz, zz⟩ := hz.split
      simp only [fermatF, xl, Option.getD_some]
      split
      · rename_i c
        split
        · rename_i t
          have t1 : x.getD n 0 = 1 := by omega
          rw [t1, Nat.mul_one, zx t1, Nat.zero_add] at cx
          obtain ⟨r, e⟩ := negateF_right (by omega) hz
          refine ⟨r, e.trans ?_⟩
          rw [cx]
          exact (((power_is_minus_one (2 ^ w) n).mul (Same.refl _ (value (2 ^ w) z : Int))).trans ⟨0, by grind⟩).symm
        · rename_i t
          have t0 : x.getD n 0 = 0 := by omega
          have t1 : z.getD n 0 = 1 := by simp only [t0, bne_iff_ne, ne_eq, Bool.or_eq_true, not_true, false_or] at c; omega
          rw [t1, Nat.mul_one, zz t1, Nat.zero_add] at cz
          obtain ⟨r, e⟩ := negateF_right (by omega) hx
          refine ⟨r, e.trans ?_⟩
          rw [cz]
          exact (((Same.refl ((2 ^ w) ^ n + 1) (value (2 ^ w) x : Int)).mul (power_is_minus_one (2 ^ w) n)).trans ⟨0, by grind⟩).symm
      · rename_i c
        simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, not_or, Decidable.not_not] at c
        have x0 : x.getD n 0 = 0 := c.1
        have z0 : z.getD n 0 = 0 := c.2
        split
        · exact whole_right hw n0 hm hx x0 hz z0
        · rename_i k m hsh
          exact fft z hz z0 x0 k m hsh rfl (fun z' h => by simp at h; subst h; exact ⟨hz, z0⟩)

/-! ## A product modulo `β^n − 1` -/

/-- `rests`: `a`, of up to `2h` limbs, modulo `β^h − 1` in `h` limbs, and modulo `β^h + 1` as a residue. -/
def restsF (β h : Nat) (a : List Nat) : List Nat × List Nat :=
  if a.length < h then (a ++ List.replicate (h - a.length) 0, a ++ List.replicate (h + 1 - a.length) 0)
  else
    let s := sum β (a.take h) (a.drop h)
    let d := difference β (a.take h) (a.drop h)
    (if s.2 then (sum β s.1 [1]).1 else s.1, settle β d.1 (-(d.2.toNat : Int)))

/-- What's taken away modulo `β^h − 1`, where `β^h` is 1. -/
theorem minus_one_power {β : Nat} (hβ : 0 < β) (h : Nat) : Same (β ^ h - 1) ((β ^ h : Nat) : Int) 1 := by
  have p : 0 < β ^ h := Nat.pow_pos hβ
  exact ⟨1, by push_cast [show 1 ≤ β ^ h by omega]; omega⟩

theorem restsF_right {β h : Nat} (hβ : 3 < β) (h0 : 0 < h) {a : List Nat} (ha : Limbs β a) (hl : a.length ≤ 2 * h) :
    let r := restsF β h a
    r.1.length = h ∧ Limbs β r.1 ∧ Same (β ^ h - 1) (value β r.1) (value β a) ∧ Residue β h r.2 ∧ Same (β ^ h + 1) (value β r.2) (value β a) := by
  have P : β ≤ β ^ h := by have := Nat.pow_le_pow_right (show 0 < β by omega) h0; simpa using this
  simp only [restsF]
  split
  · rename_i lt
    have v1 : value β (a ++ List.replicate (h - a.length) 0) = value β a := by rw [value_append, value_zeros]; simp
    have v2 : value β (a ++ List.replicate (h + 1 - a.length) 0) = value β a := by rw [value_append, value_zeros]; simp
    have va := value_lt ha
    have : β ^ a.length ≤ β ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨by simp; omega, Limbs.append.2 ⟨ha, .zeros (by omega) _⟩, by rw [v1]; exact Same.refl _ _,
      ⟨by simp; omega, Limbs.append.2 ⟨ha, .zeros (by omega) _⟩, by rw [v2]; omega⟩, by rw [v2]; exact Same.refl _ _⟩
  · rename_i lt
    have cut := value_take_drop (β := β) a h
    have l1 : (a.take h).length = h := by simp; omega
    have l2 : (a.drop h).length ≤ h := by simp; omega
    rw [l1] at cut
    obtain ⟨sv, sl, sm⟩ := sum_right (by omega) (show (a.drop h).length ≤ (a.take h).length by omega) (ha.take h) (ha.drop h)
    obtain ⟨dv, dl, dm⟩ := difference_right (by omega) (show (a.drop h).length ≤ (a.take h).length by omega) (ha.take h) (ha.drop h)
    rw [l1] at sv sl dv dl
    have vt := value_lt (ha.take h)
    have vd := value_lt (ha.drop h)
    rw [l1] at vt
    have : β ^ (a.drop h).length ≤ β ^ h := Nat.pow_le_pow_right (by omega) l2
    obtain ⟨o1, w1⟩ := one_limb (β := β) (x := 1) (by omega)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · split
      · simp [(sum_right (by omega) (show [1].length ≤ (sum β (a.take h) (a.drop h)).1.length by simp; omega) sm o1).2.1, sl]
      · exact sl
    · split
      · exact (sum_right (by omega) (show [1].length ≤ (sum β (a.take h) (a.drop h)).1.length by simp; omega) sm o1).2.2
      · exact sm
    · generalize sum β (a.take h) (a.drop h) = s at *
      split
      · rename_i c
        rw [c, Bool.toNat_true, Nat.mul_one] at sv
        obtain ⟨tv, tl, tm⟩ := sum_right (by omega) (show [1].length ≤ s.1.length by simp; omega) sm o1
        rw [w1, sl] at tv
        have none : (sum β s.1 [1]).2 = false := by
          cases e : (sum β s.1 [1]).2
          · rfl
          · rw [e, Bool.toNat_true, Nat.mul_one] at tv; omega
        rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at tv
        rw [cut]
        refine ⟨-1 - (value β (a.drop h) : Int), ?_⟩
        rw [show (value β (sum β s.1 [1]).1 : Int) = value β (a.take h) + value β (a.drop h) - (β ^ h : Nat) + 1 by omega]
        rcases Nat.eq_zero_or_pos (β ^ h) with z | p
        · omega
        · push_cast [show 1 ≤ β ^ h by omega]; grind
      · rename_i c
        simp only [Bool.not_eq_true] at c
        rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at sv
        rw [cut]
        refine ⟨-(value β (a.drop h) : Int), ?_⟩
        rw [show (value β s.1 : Int) = value β (a.take h) + value β (a.drop h) by omega]
        rcases Nat.eq_zero_or_pos (β ^ h) with z | p
        · omega
        · push_cast [show 1 ≤ β ^ h by omega]; grind
    · generalize difference β (a.take h) (a.drop h) = d at *
      have c1 : d.2.toNat ≤ 1 := by cases d.2 <;> simp
      obtain ⟨r, e⟩ := settle_right (by omega) dm (by omega) (top := -(d.2.toNat : Int)) (by omega)
      rw [dl] at r e
      refine ⟨r, e.trans ⟨(d.2.toNat : Int) - value β (a.drop h), ?_⟩⟩
      rw [cut]
      generalize d.2.toNat = c at *
      have e2 : (value β d.1 : Int) = value β (a.take h) + (β ^ h : Nat) * c - value β (a.drop h) := by
        have : (value β d.1 + value β (a.drop h) : Int) = value β (a.take h) + (β ^ h : Nat) * c := by exact_mod_cast dv
        omega
      rw [e2]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      generalize ((β ^ h : Nat) : Int) = P at *
      grind

/-- `wrapped`'s sum of the parts of `p`, `n` limbs each, modulo `β^n − 1`, into `r`. -/
def foldChunks (β n : Nat) : (fuel : Nat) → List Nat → List Nat → List Nat
  | 0, r, _ => r
  | fuel + 1, r, p =>
    if p = [] then r else
    let s := sum β r (p.take n)
    foldChunks β n fuel (if s.2 then (sum β s.1 [1]).1 else s.1) (p.drop n)

theorem foldChunks_right {β n : Nat} (hβ : 1 < β) (n0 : 0 < n) : ∀ (fuel : Nat) {r p : List Nat}, Limbs β r → r.length = n → Limbs β p →
    p.length ≤ fuel * n →
    (foldChunks β n fuel r p).length = n ∧ Limbs β (foldChunks β n fuel r p)
      ∧ Same (β ^ n - 1) (value β (foldChunks β n fuel r p)) (value β r + value β p)
  | 0, r, p, hr, lr, hp, hl => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.zero_mul] at hl; omega)
    subst this; exact ⟨lr, hr, ⟨0, by simp [foldChunks, value]⟩⟩
  | fuel + 1, r, p, hr, lr, hp, hl => by
    simp only [foldChunks]
    split
    · rename_i e; subst e; exact ⟨lr, hr, ⟨0, by simp [value]⟩⟩
    · have P : 0 < β ^ n := Nat.pow_pos (by omega)
      have m1 := minus_one_power (show 0 < β by omega) n
      have cut := value_take_drop (β := β) p n
      have lt : (p.take n).length ≤ n := by simp; omega
      obtain ⟨sv, sl, sm⟩ := sum_right hβ (show (p.take n).length ≤ r.length by omega) hr (hp.take n)
      rw [lr] at sv sl
      have vr := value_lt hr
      have vt := value_lt (hp.take n)
      have : β ^ (p.take n).length ≤ β ^ n := Nat.pow_le_pow_right (by omega) lt
      rw [lr] at vr
      generalize sum β r (p.take n) = s at *
      obtain ⟨r', er, lr', mr', vr'⟩ : ∃ r', (if s.2 then (sum β s.1 [1]).1 else s.1) = r' ∧ r'.length = n ∧ Limbs β r'
          ∧ Same (β ^ n - 1) (value β r') (value β r + value β (p.take n)) := by
        refine ⟨_, rfl, ?_⟩
        split
        · rename_i c
          rw [c, Bool.toNat_true, Nat.mul_one] at sv
          obtain ⟨o1, w1⟩ := one_limb (β := β) (x := 1) hβ
          obtain ⟨tv, tl, tm⟩ := sum_right hβ (show [1].length ≤ s.1.length by simp; omega) sm o1
          rw [w1, sl] at tv
          have none : (sum β s.1 [1]).2 = false := by
            cases e : (sum β s.1 [1]).2
            · rfl
            · rw [e, Bool.toNat_true, Nat.mul_one] at tv; omega
          rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at tv
          refine ⟨tl.trans sl, tm, ⟨-1, ?_⟩⟩
          have : (value β (sum β s.1 [1]).1 : Int) = value β r + value β (p.take n) - (β ^ n : Nat) + 1 := by omega
          rw [this]; push_cast [show 1 ≤ β ^ n by omega]; omega
        · rename_i c
          simp only [Bool.not_eq_true] at c
          rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at sv
          exact ⟨sl, sm, ⟨0, by push_cast; omega⟩⟩
      rw [er]
      obtain ⟨l2, m2, v2⟩ := foldChunks_right hβ n0 fuel mr' lr' (hp.drop n) (by simp; rw [Nat.succ_mul] at hl; omega)
      refine ⟨l2, m2, v2.trans ?_⟩
      have pw : Same (β ^ n - 1) ((β ^ (p.take n).length : Nat) * (value β (p.drop n) : Int)) (value β (p.drop n)) := by
        rcases Nat.lt_or_ge (p.take n).length n with g | g
        · -- the last part: nothing after it
          have : p.drop n = [] := by
            apply List.eq_nil_of_length_eq_zero; simp at g ⊢; omega
          rw [this]; exact ⟨0, by simp [value]⟩
        · rw [show (p.take n).length = n by omega]
          have := m1.mul (Same.refl (β ^ n - 1) (value β (p.drop n) : Int))
          exact this.trans ⟨0, by simp⟩
      have := (vr'.add (Same.refl _ (value β (p.drop n) : Int))).trans ((Same.refl _ ((value β r + value β (p.take n) : Nat) : Int)).add pw.symm)
      refine this.trans ⟨0, ?_⟩
      rw [cut]; push_cast; omega

/-- A number of `n` limbs is `β^n − 1` only where all of them are the largest. -/
theorem value_full {β : Nat} (hβ : 0 < β) {x : List Nat} (hx : Limbs β x) (h : value β x + 1 = β ^ x.length) : ∀ y ∈ x, y = β - 1 := by
  induction x with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, hs⟩ := Limbs.cons.1 hx
    have vs := value_lt hs
    simp only [value, List.length_cons, Nat.pow_succ'] at h
    have e1 : value β ys + 1 = β ^ ys.length := by
      apply Decidable.byContradiction; intro g
      have : β * (value β ys + 1) + β ≤ β * β ^ ys.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have e2 : y = β - 1 := by rw [← e1, Nat.mul_succ] at h; omega
    intro z hz
    rcases List.mem_cons.1 hz with e | e
    · rw [e, e2]
    · exact ih hs e1 z e

/-- `least`: `β^n − 1` is 0 there. -/
def leastF (β : Nat) (x : List Nat) : List Nat := if x.all (· = β - 1) then List.replicate x.length 0 else x

theorem leastF_right {β : Nat} (hβ : 1 < β) {x : List Nat} (hx : Limbs β x) (x0 : 0 < x.length) :
    (leastF β x).length = x.length ∧ Limbs β (leastF β x) ∧ value β (leastF β x) < β ^ x.length - 1
      ∧ Same (β ^ x.length - 1) (value β (leastF β x)) (value β x) := by
  have vx := value_lt hx
  have P : β ≤ β ^ x.length := by have := Nat.pow_le_pow_right (show 0 < β by omega) x0; simpa using this
  simp only [leastF]
  split
  · rename_i a
    have e : x = List.replicate x.length (β - 1) := List.eq_replicate_iff.2 ⟨rfl, by simpa using a⟩
    have v := value_max (show 0 < β by omega) x.length
    rw [← e] at v
    refine ⟨by simp, .zeros (by omega) _, by rw [value_zeros]; omega, ⟨-1, ?_⟩⟩
    rw [value_zeros]; omega
  · rename_i a
    refine ⟨rfl, hx, ?_, Same.refl _ _⟩
    apply Decidable.byContradiction; intro g
    have full := value_full (show 0 < β by omega) hx (by omega)
    exact a (by simpa using full)

theorem half_alg {A t Q T Bw b V q : Nat} (h1 : A + Q * t = q) (h2 : 2 * q + b = V) (hT : Bw = 2 * T) (hQ : 1 ≤ Q * Bw) :
    2 * (A + Q * (t + T * b)) = V + (Q * Bw - 1) * b := by
  subst hT
  rw [Nat.sub_mul, Nat.one_mul]
  have e : 2 * (A + Q * (t + T * b)) = 2 * (A + Q * t) + Q * (2 * T) * b := by grind
  have f : b ≤ Q * (2 * T) * b := Nat.le_mul_of_pos_left _ hQ
  omega

/-- `wrapped`'s half modulo `β^h − 1`, which is odd: the bits turned by one, the lowest to the top. -/
def halfF (w : Nat) (d : List Nat) : List Nat :=
  let s := shrFrom w 1 d
  s.take (d.length - 1) ++ [s.getD (d.length - 1) 0 ||| (d.headD 0 % 2) <<< (w - 1)]

theorem halfF_right {w : Nat} (hw : 1 ≤ w) {d : List Nat} (hd : Limbs (2 ^ w) d) (d0 : 0 < d.length) :
    2 * value (2 ^ w) (halfF w d) = value (2 ^ w) d + ((2 ^ w) ^ d.length - 1) * (value (2 ^ w) d % 2)
      ∧ (halfF w d).length = d.length ∧ Limbs (2 ^ w) (halfF w d) := by
  obtain ⟨sv, sl, sm⟩ := shrFrom_right (k := 1) hw hd
  simp only [halfF]
  generalize shrFrom w 1 d = sd at *
  obtain ⟨cut, lt, lm, tl, vl⟩ := split_top (n := d.length - 1) (by omega) sm
  have P : (2 ^ w) ^ d.length = (2 ^ w) ^ (d.length - 1) * 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hw' : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  -- the lowest bit of the number is that of its lowest limb
  have low : d.headD 0 % 2 = value (2 ^ w) d % 2 := by
    cases d with
    | nil => simp at d0
    | cons x xs => simp only [List.headD_cons, value]; rw [hw', Nat.mul_assoc, Nat.add_mul_mod_self_left]
  -- the highest limb has its top bit free
  have top : sd.getD (d.length - 1) 0 < 2 ^ (w - 1) := by
    have : value (2 ^ w) sd < (2 ^ w) ^ (d.length - 1) * 2 ^ (w - 1) := by
      rw [sv]
      have := value_lt hd
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rw [P] at this
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (w - 1)) 2, ← hw']; exact this
    apply Decidable.byContradiction; intro g
    have : (2 ^ w) ^ (d.length - 1) * 2 ^ (w - 1) ≤ (2 ^ w) ^ (d.length - 1) * sd.getD (d.length - 1) 0 := Nat.mul_le_mul_left _ (by omega)
    omega
  have b1 : d.headD 0 % 2 ≤ 1 := by omega
  have or : sd.getD (d.length - 1) 0 ||| (d.headD 0 % 2) <<< (w - 1) = sd.getD (d.length - 1) 0 + 2 ^ (w - 1) * (d.headD 0 % 2) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.or_comm, or_eq_add top]; omega
  rw [or]
  have l1 : (sd.take (d.length - 1)).length = d.length - 1 := lt
  have bb : 2 ^ (w - 1) * (d.headD 0 % 2) ≤ 2 ^ (w - 1) * 1 := Nat.mul_le_mul_left _ b1
  refine ⟨?_, by simp [lt]; omega, Limbs.append.2 ⟨lm, Limbs.cons.2 ⟨by rw [hw']; omega, .nil⟩⟩⟩
  rw [value_snoc, l1, low, P]
  have dv := Nat.div_add_mod (value (2 ^ w) d) 2
  rw [cut, Nat.pow_one] at sv
  exact half_alg sv dv hw' (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))

/-- Remainders by `M` and by `M + 2`, for an odd `M`, make that by their product (the Chinese remainders). -/
theorem Same.crt {M : Nat} (odd : M % 2 = 1) {a b : Int} (h1 : Same M a b) (h2 : Same (M + 2) a b) : Same (M * (M + 2)) a b := by
  obtain ⟨u, eu⟩ := h2
  obtain ⟨v, ev⟩ := h1
  -- `(M + 2)·u = M·v`, so `2u = M·(v − u)`, where `v − u` is even
  have e : 2 * u = (M : Int) * (v - u) := by push_cast at eu; rw [Int.mul_sub]; grind
  have even : (v - u) % 2 = 0 := by
    have : ((M : Int) * (v - u)) % 2 = 0 := by rw [← e]; simp
    rw [Int.mul_emod] at this
    have m1 : (M : Int) % 2 = 1 := by omega
    rw [m1, Int.one_mul, Int.emod_emod_of_dvd _ (by decide)] at this
    exact this
  obtain ⟨t, et⟩ : ∃ t, v - u = 2 * t := ⟨(v - u) / 2, by omega⟩
  have : u = (M : Int) * t := by rw [et] at e; grind
  exact ⟨t, by rw [eu, this]; push_cast; grind⟩

theorem Same.of_mod {m X : Nat} : Same m ((X % m : Nat) : Int) X := by
  refine ⟨-((X / m : Nat) : Int), ?_⟩
  have := Nat.div_add_mod X m
  rw [Int.mul_neg]; omega

/-- A number below `m` that's `X` modulo `m` is `X mod m`. -/
theorem Same.mod_eq {m R X : Nat} (h : Same m (R : Int) (X : Int)) (hR : R < m) : R = X % m := by
  have p : 0 < m := by omega
  refine Same.eq (h.trans ⟨X / m, ?_⟩) hR (Nat.mod_lt _ p)
  have := Nat.div_add_mod X m
  have e : (X : Int) = (X % m : Nat) + (m : Int) * (X / m : Nat) := by exact_mod_cast (by omega : X = X % m + m * (X / m))
  exact e

/-- `wrapped`: `a·b` modulo `β^n − 1`, or `a²` without `b`: the whole product, its parts of `n` limbs added up, below `halves` limbs or for an odd `n`;
else from the remainders modulo `β^h − 1` and `β^h + 1` for `h = n/2`. -/
def wrappedF (w halves : Nat) (sh : Nat → Option (Nat × Nat)) (mul : List Nat → List Nat → List Nat) : (fuel : Nat) → (n : Nat) → List Nat →
    Option (List Nat) → List Nat
  | 0, n, _, _ => List.replicate n 0
  | fuel + 1, n, a, b =>
    if n < halves ∨ n % 2 = 1 then
      let c := b.getD a
      let p := if c.length ≤ a.length then mul a c else mul c a
      leastF (2 ^ w) (foldChunks (2 ^ w) n p.length (List.replicate n 0) p)
    else
      let h := n / 2
      let ra := restsF (2 ^ w) h a
      let rb := b.map (restsF (2 ^ w) h)
      let hi := wrappedF w halves sh mul fuel h ra.1 (rb.map (·.1))
      let x := fermatF w sh mul n ra.2 (rb.map (·.2))
      let d1 := difference (2 ^ w) hi (x.take h)
      let d1 := if d1.2 then (difference (2 ^ w) d1.1 [1]).1 else d1.1
      let d2 := difference (2 ^ w) d1 [x.getD h 0]
      let d2 := if d2.2 then (difference (2 ^ w) d2.1 [1]).1 else d2.1
      let t := halfF w (leastF (2 ^ w) d2)
      let s := sum (2 ^ w) (x.take h) t
      s.1 ++ (sum (2 ^ w) t [x.getD h 0 + s.2.toNat]).1

/-- `A − B` modulo `β^h − 1` with what's borrowed taken back as 1: `sub_from` and a 1 less where it borrows. -/
theorem minusOne_sub {β h : Nat} (hβ : 1 < β) {A B : List Nat} (hA : Limbs β A) (hB : Limbs β B) (lA : A.length = h) (lB : B.length ≤ h) (h0 : 0 < h) :
    let d := difference β A B
    let r := if d.2 then (difference β d.1 [1]).1 else d.1
    r.length = h ∧ Limbs β r ∧ Same (β ^ h - 1) (value β r) ((value β A : Int) - value β B) := by
  obtain ⟨dv, dl, dm⟩ := difference_right hβ (show B.length ≤ A.length by omega) hA hB
  rw [lA] at dv dl
  have vB := value_lt hB
  have : β ^ B.length ≤ β ^ h := Nat.pow_le_pow_right (by omega) lB
  have P : 0 < β ^ h := Nat.pow_pos (by omega)
  simp only
  generalize difference β A B = d at *
  split
  · rename_i c
    rw [c, Bool.toNat_true, Nat.mul_one] at dv
    obtain ⟨o1, w1⟩ := one_limb (β := β) (x := 1) hβ
    obtain ⟨ev, el, em⟩ := difference_right hβ (show [1].length ≤ d.1.length by simp; omega) dm o1
    have nb := difference_borrow hβ (show [1].length ≤ d.1.length by simp; omega) dm o1
    rw [w1, dl] at ev
    rw [w1] at nb
    have none : (difference β d.1 [1]).2 = false := by
      cases e : (difference β d.1 [1]).2
      · rfl
      · have := nb.1 e; omega
    rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at ev
    refine ⟨el.trans dl, em, ⟨1, ?_⟩⟩
    omega
  · rename_i c
    simp only [Bool.not_eq_true] at c
    rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at dv
    exact ⟨dl, dm, ⟨0, by omega⟩⟩

/-- **`wrapped` gives `a·b` modulo `β^n − 1`,** or `a²`, below it, for numbers of up to `n` limbs. -/
theorem wrappedF_right {w halves : Nat} (hw : 2 ≤ w) {sh : Nat → Option (Nat × Nat)} (hs : Shapes w sh) {mul : List Nat → List Nat → List Nat}
    (hm : Multiplies (2 ^ w) mul) (fuel : Nat) : ∀ {n : Nat}, 0 < n → n < fuel → ∀ {a : List Nat} {b : Option (List Nat)}, Limbs (2 ^ w) a →
    a.length ≤ n → (∀ c, b = some c → Limbs (2 ^ w) c ∧ c.length ≤ n) →
    (wrappedF w halves sh mul fuel n a b).length = n ∧ Limbs (2 ^ w) (wrappedF w halves sh mul fuel n a b)
      ∧ value (2 ^ w) (wrappedF w halves sh mul fuel n a b) = value (2 ^ w) a * value (2 ^ w) (b.getD a) % ((2 ^ w) ^ n - 1) := by
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  induction fuel with
  | zero => intro n _ h; omega
  | succ fuel ih =>
    intro n n0 hf a b ha la hb
    obtain ⟨c, hc, mc, lc⟩ : ∃ c, b.getD a = c ∧ Limbs (2 ^ w) c ∧ c.length ≤ n := by
      cases b with
      | none => exact ⟨a, rfl, ha, la⟩
      | some c => exact ⟨c, rfl, hb c rfl⟩
    have Pn : 2 ^ w ≤ (2 ^ w) ^ n := by have := Nat.pow_le_pow_right (show 0 < 2 ^ w by omega) n0; simpa using this
    simp only [wrappedF]
    split
    · -- the whole product, folded
      rw [hc]
      obtain ⟨p, ep, vp, lp, mp⟩ : ∃ p, (if c.length ≤ a.length then mul a c else mul c a) = p ∧ value (2 ^ w) p = value (2 ^ w) a * value (2 ^ w) c
          ∧ p.length = a.length + c.length ∧ Limbs (2 ^ w) p := by
        refine ⟨_, rfl, ?_⟩
        split
        · exact hm a c ha mc
        · obtain ⟨v, l, m⟩ := hm c a mc ha
          exact ⟨by rw [v, Nat.mul_comm], by rw [l, Nat.add_comm], m⟩
      rw [ep]
      obtain ⟨fl, fm, fv⟩ := foldChunks_right (show 1 < 2 ^ w by omega) n0 p.length (r := List.replicate n 0) (.zeros (by omega) _) (by simp) mp
        (Nat.le_mul_of_pos_right _ n0)
      obtain ⟨ll, lm, lv, ls⟩ := leastF_right (show 1 < 2 ^ w by omega) fm (by omega)
      rw [fl] at ll lv ls
      refine ⟨ll, lm, ?_⟩
      rw [← vp]
      apply Same.mod_eq _ lv
      refine ls.trans (fv.trans ⟨0, ?_⟩)
      rw [value_zeros]; simp
    · rename_i big
      obtain ⟨h, hh⟩ : ∃ h, n / 2 = h := ⟨_, rfl⟩
      have n2 : n = 2 * h := by omega
      have h0 : 0 < h := by omega
      have P0 : 2 ^ w ≤ (2 ^ w) ^ h := by have := Nat.pow_le_pow_right (show 0 < 2 ^ w by omega) h0; simpa using this
      rw [hh]
      -- the remainders of both
      obtain ⟨l1, m1, s1, r2, s2⟩ := restsF_right hβ h0 ha (by omega)
      generalize restsF (2 ^ w) h a = ra at *
      obtain ⟨rb, erb, hrb⟩ : ∃ rb, b.map (restsF (2 ^ w) h) = rb ∧ ∃ q : List Nat × List Nat, rb.getD ra = q ∧ q.1.length = h ∧ Limbs (2 ^ w) q.1
          ∧ Same ((2 ^ w) ^ h - 1) (value (2 ^ w) q.1) (value (2 ^ w) c) ∧ Residue (2 ^ w) h q.2
          ∧ Same ((2 ^ w) ^ h + 1) (value (2 ^ w) q.2) (value (2 ^ w) c)
          ∧ (rb.map (·.1)).getD ra.1 = q.1 ∧ (rb.map (·.2)).getD ra.2 = q.2
          ∧ (∀ z, rb.map (·.1) = some z → Limbs (2 ^ w) z ∧ z.length ≤ h) ∧ (∀ z, rb.map (·.2) = some z → Residue (2 ^ w) h z) := by
        refine ⟨_, rfl, ?_⟩
        cases b with
        | none =>
          simp only [Option.getD_none] at hc; subst hc
          exact ⟨ra, rfl, l1, m1, s1, r2, s2, rfl, rfl, by simp, by simp⟩
        | some c' =>
          simp only [Option.getD_some] at hc; subst hc
          obtain ⟨q1, q2, q3, q4, q5⟩ := restsF_right hβ h0 mc (by omega)
          exact ⟨restsF (2 ^ w) h c', rfl, q1, q2, q3, q4, q5, rfl, rfl, by simp; exact ⟨q2, by omega⟩, by simp; exact q4⟩
      rw [erb]
      obtain ⟨q, eq, ql, qm, qs1, qr, qs2, eq1, eq2, hq1, hq2⟩ := hrb
      -- modulo `β^h − 1`, and modulo `β^h + 1`
      obtain ⟨hl, hlm, hv⟩ := ih h0 (by omega) m1 (by omega) hq1
      rw [eq1] at hv
      obtain ⟨xr, xs⟩ := fermatF_right hw hs hm n (by omega) h0 r2 hq2
      rw [eq2] at xs
      generalize wrappedF w halves sh mul fuel h ra.1 (rb.map (·.1)) = hi at *
      generalize fermatF w sh mul n ra.2 (rb.map (·.2)) = x at *
      obtain ⟨cx, lx, mx, tx, zx⟩ := xr.split
      -- `hi − x` modulo `β^h − 1`
      obtain ⟨dl1, dm1, ds1⟩ := minusOne_sub (show 1 < 2 ^ w by omega) hlm mx hl (Nat.le_of_eq lx) h0
      generalize (if (difference (2 ^ w) hi (x.take h)).2 then (difference (2 ^ w) (difference (2 ^ w) hi (x.take h)).1 [1]).1
        else (difference (2 ^ w) hi (x.take h)).1) = d1 at *
      obtain ⟨o, w0⟩ := one_limb (β := 2 ^ w) (x := x.getD h 0) (by omega)
      obtain ⟨dl2, dm2, ds2⟩ := minusOne_sub (show 1 < 2 ^ w by omega) dm1 o dl1 (by simp; omega) h0
      generalize (if (difference (2 ^ w) d1 [x.getD h 0]).2 then (difference (2 ^ w) (difference (2 ^ w) d1 [x.getD h 0]).1 [1]).1
        else (difference (2 ^ w) d1 [x.getD h 0]).1) = d2 at *
      rw [w0] at ds2
      obtain ⟨ll, lm, lv, ls⟩ := leastF_right (show 1 < 2 ^ w by omega) dm2 (by omega)
      rw [dl2] at ll lv ls
      generalize leastF (2 ^ w) d2 = d at *
      -- half of it
      obtain ⟨tv, tl, tm⟩ := halfF_right (show 1 ≤ w by omega) lm (by omega)
      rw [ll] at tv tl
      generalize halfF w d = t at *
      -- and `x + (β^h + 1)·t`
      obtain ⟨svx, slx, smx⟩ := sum_right (show 1 < 2 ^ w by omega) (show t.length ≤ (x.take h).length by rw [lx, tl]; exact Nat.le_refl _) (mx) tm
      rw [lx] at svx slx
      generalize sum (2 ^ w) (x.take h) t = sx at *
      have vt := value_lt tm
      rw [tl] at vt
      have c1 : sx.2.toNat ≤ 1 := by cases sx.2 <;> simp
      have vxl := value_lt mx
      rw [lx] at vxl
      -- `t` is below `β^h − 1`
      have tbound : value (2 ^ w) t + 2 ≤ (2 ^ w) ^ h := by
        have : value (2 ^ w) d % 2 ≤ 1 := by omega
        have := Nat.mul_le_mul_left ((2 ^ w) ^ h - 1) this
        omega
      -- nothing above `β^h`
      have top : x.getD h 0 + sx.2.toNat ≤ 1 := by
        by_cases g : x.getD h 0 = 1
        · have := zx g
          have : sx.2.toNat = 0 := by
            cases e : sx.2
            · rfl
            · rw [e, Bool.toNat_true, Nat.mul_one] at svx; omega
          omega
        · omega
      obtain ⟨o2, w2⟩ := one_limb (β := 2 ^ w) (x := x.getD h 0 + sx.2.toNat) (by omega)
      obtain ⟨uv, ul, um⟩ := sum_right (show 1 < 2 ^ w by omega) (show [x.getD h 0 + sx.2.toNat].length ≤ t.length by simp; omega) tm o2
      rw [w2, tl] at uv
      rw [tl] at ul
      have none : (sum (2 ^ w) t [x.getD h 0 + sx.2.toNat]).2 = false := by
        cases e : (sum (2 ^ w) t [x.getD h 0 + sx.2.toNat]).2
        · rfl
        · rw [e, Bool.toNat_true, Nat.mul_one] at uv; omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at uv
      generalize sum (2 ^ w) t [x.getD h 0 + sx.2.toNat] = u at *
      have vr : value (2 ^ w) (sx.1 ++ u.1) = value (2 ^ w) x + ((2 ^ w) ^ h + 1) * value (2 ^ w) t := by
        rw [value_append, slx, uv, cx]
        have : value (2 ^ w) sx.1 = value (2 ^ w) (x.take h) + value (2 ^ w) t - (2 ^ w) ^ h * sx.2.toNat := by omega
        rw [this]
        have : (2 ^ w) ^ h * sx.2.toNat ≤ value (2 ^ w) (x.take h) + value (2 ^ w) t := by omega
        grind
      refine ⟨by simp [slx, ul]; omega, Limbs.append.2 ⟨smx, um⟩, ?_⟩
      rw [vr, hc]
      have M2 : (2 ^ w) ^ n - 1 = ((2 ^ w) ^ h - 1) * ((2 ^ w) ^ h - 1 + 2) := by
        rw [n2, Nat.pow_mul', show (2 ^ w) ^ h - 1 + 2 = (2 ^ w) ^ h + 1 by omega]
        generalize (2 ^ w) ^ h = B at *
        obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
        rw [Nat.pow_two, show (B' + 1) * (B' + 1) = B' * (B' + 1 + 1) + 1 by grind, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have bound : value (2 ^ w) x + ((2 ^ w) ^ h + 1) * value (2 ^ w) t < (2 ^ w) ^ n - 1 := by
        rw [M2]
        have := xr.most
        have : ((2 ^ w) ^ h + 1) * value (2 ^ w) t ≤ ((2 ^ w) ^ h + 1) * ((2 ^ w) ^ h - 2) := Nat.mul_le_mul_left _ (by omega)
        generalize (2 ^ w) ^ h = B at *
        have e : (B - 1) * (B - 1 + 2) = (B + 1) * (B - 2) + B + 1 := by
          obtain ⟨B', rfl⟩ : ∃ B', B = B' + 2 := ⟨B - 2, by omega⟩
          simp only [Nat.add_sub_cancel]; grind
        omega
      apply Same.mod_eq _ bound
      rw [M2]
      have odd : ((2 ^ w) ^ h - 1) % 2 = 1 := by
        have e : (2 ^ w) ^ h = 2 * (2 ^ (w - 1) * (2 ^ w) ^ (h - 1)) := by
          have e1 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
          have e2 : 2 ^ w * (2 ^ w) ^ (h - 1) = (2 ^ w) ^ h := by rw [← Nat.pow_succ']; congr 1; omega
          rw [← Nat.mul_assoc, e1, e2]
        omega
      refine Same.crt odd ?_ ?_
      · -- modulo `β^h − 1`: `x + 2t`, which is `x + d`, which is `hi`
        have q1 : Same ((2 ^ w) ^ h - 1) (value (2 ^ w) hi) (value (2 ^ w) a * value (2 ^ w) c) := by
          have e : Same ((2 ^ w) ^ h - 1) (value (2 ^ w) hi) (value (2 ^ w) ra.1 * value (2 ^ w) q.1) := by
            rw [hv]; exact Same.of_mod
          exact e.trans (by push_cast; exact s1.mul qs1)
        have A1 : Same ((2 ^ w) ^ h - 1) (((value (2 ^ w) x + ((2 ^ w) ^ h + 1) * value (2 ^ w) t : Nat) : Int))
            ((value (2 ^ w) x : Int) + 2 * value (2 ^ w) t) := ⟨value (2 ^ w) t, by push_cast [show 1 ≤ (2 ^ w) ^ h by omega]; grind⟩
        have tv' : (2 * value (2 ^ w) t : Int) = value (2 ^ w) d + ((2 ^ w) ^ h - 1 : Nat) * (value (2 ^ w) d % 2 : Nat) := by exact_mod_cast tv
        have A2 : Same ((2 ^ w) ^ h - 1) (2 * (value (2 ^ w) t : Int)) (value (2 ^ w) d) := ⟨(value (2 ^ w) d % 2 : Nat), tv'⟩
        have A3 : Same ((2 ^ w) ^ h - 1) (value (2 ^ w) x : Int) ((value (2 ^ w) (x.take h) : Int) + x.getD h 0) :=
          ⟨x.getD h 0, by rw [cx]; push_cast [show 1 ≤ (2 ^ w) ^ h by omega]; grind⟩
        have e3 : Same ((2 ^ w) ^ h - 1) (value (2 ^ w) d) ((value (2 ^ w) hi : Int) - value (2 ^ w) (x.take h) - x.getD h 0) :=
          ls.trans (ds2.trans (ds1.sub (Same.refl _ _)))
        have e4 : Same ((2 ^ w) ^ h - 1) (((value (2 ^ w) (x.take h) : Int) + x.getD h 0) + value (2 ^ w) d) (value (2 ^ w) hi) :=
          ((Same.refl _ _).add e3).trans ⟨0, by omega⟩
        rw [Int.natCast_mul]
        exact A1.trans ((A3.add A2).trans (e4.trans q1))
      · -- modulo `β^h + 1`: `x`
        rw [show (2 ^ w) ^ h - 1 + 2 = (2 ^ w) ^ h + 1 by omega, Int.natCast_mul]
        have B1 : Same ((2 ^ w) ^ h + 1) (((value (2 ^ w) x + ((2 ^ w) ^ h + 1) * value (2 ^ w) t : Nat) : Int)) (value (2 ^ w) x) :=
          ⟨value (2 ^ w) t, by push_cast; omega⟩
        exact B1.trans (xs.trans (s2.mul qs2))

/-! ## The whole product, and the shapes -/

/-- `product_into`'s loop: `r` is the product of `b`, of `bl` limbs, and the pieces of `a` so far, and `mul` that of the next one: its lowest `bl` limbs
are added to the highest ones of `r`, and the others are above them. -/
def piecesF (β bl piece : Nat) (mul : List Nat → List Nat) : (fuel : Nat) → List Nat → List Nat → List Nat
  | 0, r, _ => r
  | fuel + 1, r, a =>
    if a = [] then r else
    let x := (mul (a.take piece)).take ((a.take piece).length + bl)
    piecesF β bl piece mul fuel (r.take (r.length - bl) ++ (sum β (r.drop (r.length - bl) ++ x.drop bl) (x.take bl)).1) (a.drop piece)

/-- `ok` says of which pieces `mul` is asked. -/
theorem piecesF_right {β bl piece B : Nat} (hβ : 1 < β) (hB : B < β ^ bl) (p0 : 0 < piece) {mul : List Nat → List Nat} {ok : List Nat → Prop}
    (hm : ∀ p, ok p → Limbs β p → 0 < p.length → p.length ≤ piece →
      Limbs β (mul p) ∧ p.length + bl ≤ (mul p).length ∧ value β ((mul p).take (p.length + bl)) = value β p * B) :
    ∀ (fuel : Nat) {r a : List Nat}, Limbs β r → bl ≤ r.length → Limbs β a → a.length ≤ fuel →
    (∀ k, (a.drop (k * piece)).take piece ≠ [] → ok ((a.drop (k * piece)).take piece)) →
    Limbs β (piecesF β bl piece mul fuel r a) ∧ (piecesF β bl piece mul fuel r a).length = r.length + a.length
      ∧ value β (piecesF β bl piece mul fuel r a) = value β r + β ^ (r.length - bl) * (value β a * B)
  | 0, r, a, hr, _, _, hl, _ => by
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact ⟨hr, by simp [piecesF], by simp [piecesF, value]⟩
  | fuel + 1, r, a, hr, lr, ha, hl, hok => by
    simp only [piecesF]
    split
    · rename_i e; subst e; exact ⟨hr, by simp, by simp [value]⟩
    · rename_i ne
      have a0 : 0 < a.length := List.length_pos_iff.2 ne
      have lp : (a.take piece).length ≤ piece := by simp; omega
      have lp0 : 0 < (a.take piece).length := by simp; omega
      obtain ⟨xm, xl, xv⟩ := hm (a.take piece) (by simpa using hok 0 (by simpa using List.length_pos_iff.1 lp0)) (ha.take _) lp0 lp
      have cuta := value_take_drop (β := β) a piece
      have vp := value_lt (ha.take piece)
      have hlen : (a.take piece).length + (a.drop piece).length = a.length := by simp; omega
      have hrest := ha.drop piece
      have hok' : ∀ k, ((a.drop piece).drop (k * piece)).take piece ≠ [] → ok (((a.drop piece).drop (k * piece)).take piece) := by
        intro k; rw [List.drop_drop, show piece + k * piece = (k + 1) * piece by rw [Nat.succ_mul, Nat.add_comm]]; exact hok (k + 1)
      generalize a.take piece = p at *
      generalize a.drop piece = rest at *
      generalize hx : (mul p).take (p.length + bl) = x at *
      have lx : x.length = p.length + bl := by rw [← hx]; simp; omega
      have mx : Limbs β x := by rw [← hx]; exact xm.take _
      have cutx := value_take_drop (β := β) x bl
      have ltx : (x.take bl).length = bl := by simp; omega
      have ldx : (x.drop bl).length = p.length := by simp; omega
      rw [ltx] at cutx
      have cutr := value_take_drop (β := β) r (r.length - bl)
      have ltr : (r.take (r.length - bl)).length = r.length - bl := by simp
      have ldr : (r.drop (r.length - bl)).length = bl := by simp; omega
      rw [ltr] at cutr
      have vh := value_lt (hr.drop (r.length - bl))
      rw [ldr] at vh
      have ly : (r.drop (r.length - bl) ++ x.drop bl).length = bl + p.length := by rw [List.length_append, ldr, ldx]
      have vy : value β (r.drop (r.length - bl) ++ x.drop bl) = value β (r.drop (r.length - bl)) + β ^ bl * value β (x.drop bl) := by
        rw [value_append, ldr]
      obtain ⟨sv, sl, sm⟩ := sum_right hβ (show (x.take bl).length ≤ (r.drop (r.length - bl) ++ x.drop bl).length by omega)
        (Limbs.append.2 ⟨hr.drop _, mx.drop _⟩) (mx.take bl)
      rw [ly, vy] at sv
      rw [ly] at sl
      generalize sum β (r.drop (r.length - bl) ++ x.drop bl) (x.take bl) = s at *
      -- nothing goes out above: the highest limbs of `r` and the product are less than `β^(p + b)`
      have bound : value β (r.drop (r.length - bl)) + value β p * B < β ^ (bl + p.length) := by
        have h1 : value β p * B ≤ (β ^ p.length - 1) * B := Nat.mul_le_mul_right _ (by omega)
        have h2 : (β ^ p.length - 1) * B ≤ (β ^ p.length - 1) * β ^ bl := Nat.mul_le_mul_left _ (by omega)
        have P0 : 1 ≤ β ^ p.length := Nat.one_le_pow _ _ (by omega)
        have h3 : (β ^ p.length - 1) * β ^ bl + β ^ bl = β ^ p.length * β ^ bl := by
          rw [← Nat.succ_mul]; congr 1; omega
        rw [Nat.pow_add, Nat.mul_comm (β ^ bl)]; omega
      have none : s.2 = false := by
        cases e : s.2
        · rfl
        · rw [e, Bool.toNat_true, Nat.mul_one] at sv; omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at sv
      have vs : value β s.1 = value β (r.drop (r.length - bl)) + value β p * B := by omega
      have lr' : (r.take (r.length - bl) ++ s.1).length = r.length + p.length := by rw [List.length_append, ltr, sl]; omega
      have mr' : Limbs β (r.take (r.length - bl) ++ s.1) := Limbs.append.2 ⟨hr.take _, sm⟩
      have vr' : value β (r.take (r.length - bl) ++ s.1) = value β r + β ^ (r.length - bl) * (value β p * B) := by
        rw [value_append, ltr, vs, cutr, Nat.mul_add]; omega
      obtain ⟨m, l, v⟩ := piecesF_right hβ hB p0 hm fuel mr' (by omega) hrest (by omega) hok'
      refine ⟨m, by rw [l, lr']; omega, ?_⟩
      rw [v, vr', lr', cuta, show r.length + p.length - bl = r.length - bl + p.length by omega, Nat.pow_add]
      generalize β ^ (r.length - bl) = P at *
      generalize β ^ p.length = Q at *
      grind

/-- `product_into`: `a·b`, or `a²` without `b`, by products modulo `β^n − 1` for the `n` that `len` says, one for each `n − bl` limbs of `a`. -/
def productF (w halves : Nat) (sh : Nat → Option (Nat × Nat)) (mul : List Nat → List Nat → List Nat) (len : Nat → Nat → Nat) (a : List Nat)
    (b : Option (List Nat)) : List Nat :=
  let bl := (b.getD a).length
  let n := len a.length bl
  piecesF (2 ^ w) bl (n - bl) (fun p => wrappedF w halves sh mul (n + 1) n p b) a.length (List.replicate bl 0) a

/-- A product modulo `β^n − 1` of numbers that have no more than `n` limbs together is their product. -/
theorem wrappedF_whole {w halves : Nat} (hw : 2 ≤ w) {sh : Nat → Option (Nat × Nat)} (hs : Shapes w sh) {mul : List Nat → List Nat → List Nat}
    (hm : Multiplies (2 ^ w) mul) {n : Nat} {a : List Nat} {b : Option (List Nat)} (ha : Limbs (2 ^ w) a) (hb : ∀ c, b = some c → Limbs (2 ^ w) c)
    (h0 : 0 < a.length + (b.getD a).length) (hn : a.length + (b.getD a).length ≤ n) :
    let x := wrappedF w halves sh mul (n + 1) n a b
    Limbs (2 ^ w) x ∧ x.length = n ∧ value (2 ^ w) (x.take (a.length + (b.getD a).length)) = value (2 ^ w) a * value (2 ^ w) (b.getD a) := by
  obtain ⟨c, hc, mc⟩ : ∃ c, b.getD a = c ∧ Limbs (2 ^ w) c := by
    cases b with
    | none => exact ⟨a, rfl, ha⟩
    | some c => exact ⟨c, rfl, hb c rfl⟩
  have hbc : ∀ z, b = some z → Limbs (2 ^ w) z ∧ z.length ≤ a.length + c.length := by
    intro z hz; subst hz; simp only [Option.getD_some] at hc; subst hc; exact ⟨mc, by omega⟩
  rw [hc] at h0 hn ⊢
  obtain ⟨wl, wm, wv⟩ := wrappedF_right (halves := halves) hw hs hm (n + 1) (n := n) (by omega) (by omega) ha (by omega)
    (b := b) (fun z hz => ⟨(hbc z hz).1, by have := (hbc z hz).2; omega⟩)
  rw [hc] at wv
  simp only
  generalize wrappedF w halves sh mul (n + 1) n a b = x at *
  refine ⟨wm, wl, ?_⟩
  -- the product is below `β^n − 1`
  have va := value_lt ha
  have vc := value_lt mc
  have pw : (2 ^ w) ^ (a.length + c.length) ≤ (2 ^ w) ^ n := Nat.pow_le_pow_right (Nat.two_pow_pos w) hn
  have below : value (2 ^ w) a * value (2 ^ w) c < (2 ^ w) ^ n - 1 := by
    have : value (2 ^ w) a * value (2 ^ w) c ≤ ((2 ^ w) ^ a.length - 1) * ((2 ^ w) ^ c.length - 1) := Nat.mul_le_mul (by omega) (by omega)
    have e : ((2 ^ w) ^ a.length - 1) * ((2 ^ w) ^ c.length - 1) + 1 < (2 ^ w) ^ (a.length + c.length) ∨ value (2 ^ w) a * value (2 ^ w) c = 0 := by
      rw [Nat.pow_add]
      have p1 : 1 ≤ (2 ^ w) ^ a.length := Nat.one_le_pow _ _ (Nat.two_pow_pos w)
      have p2 : 1 ≤ (2 ^ w) ^ c.length := Nat.one_le_pow _ _ (Nat.two_pow_pos w)
      generalize (2 ^ w) ^ a.length = A at *
      generalize (2 ^ w) ^ c.length = C at *
      rcases Nat.lt_or_ge 1 A with g | g
      · rcases Nat.lt_or_ge 1 C with g' | g'
        · left
          obtain ⟨A', rfl⟩ : ∃ A', A = A' + 2 := ⟨A - 2, by omega⟩
          obtain ⟨C', rfl⟩ : ∃ C', C = C' + 2 := ⟨C - 2, by omega⟩
          simp only [show A' + 2 - 1 = A' + 1 by omega, show C' + 2 - 1 = C' + 1 by omega]; grind
        · right; have : C = 1 := by omega
          subst this; simp at vc; simp [vc]
      · right; have : A = 1 := by omega
        subst this; simp at va; simp [va]
    have : 2 ^ w ≤ (2 ^ w) ^ n := by have := Nat.pow_le_pow_right (Nat.two_pow_pos w) (show 1 ≤ n by omega); simpa using this
    have : 2 ≤ 2 ^ w := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ w by omega); simpa using this
    rcases e with e | e <;> omega
  rw [Nat.mod_eq_of_lt below] at wv
  have prod : value (2 ^ w) a * value (2 ^ w) c < (2 ^ w) ^ (a.length + c.length) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' va vc
  have cut := value_take_drop (β := 2 ^ w) x (a.length + c.length)
  have lt : (x.take (a.length + c.length)).length = a.length + c.length := by simp; omega
  rw [lt] at cut
  have : value (2 ^ w) (x.drop (a.length + c.length)) = 0 := by
    apply Nat.eq_zero_of_not_pos; intro g
    have := Nat.mul_le_mul_left ((2 ^ w) ^ (a.length + c.length)) (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 g))
    omega
  rw [this, Nat.mul_zero, Nat.add_zero] at cut
  omega

/-- **`product_into` gives `a·b`,** in as many limbs as both have together, for a `b` that's no longer and not empty, and any lengths with room for `b` and
a limb more, and for all of `a²`. -/
theorem productF_right {w halves : Nat} (hw : 2 ≤ w) {sh : Nat → Option (Nat × Nat)} (hs : Shapes w sh) {mul : List Nat → List Nat → List Nat}
    (hm : Multiplies (2 ^ w) mul) {len : Nat → Nat → Nat} (hl : ∀ x y, 0 < y → y ≤ x → y < len x y) (hl2 : ∀ x, 2 * x ≤ len x x) {a : List Nat}
    {b : Option (List Nat)} (ha : Limbs (2 ^ w) a) (hb : ∀ c, b = some c → Limbs (2 ^ w) c) (b0 : 0 < (b.getD a).length)
    (hab : (b.getD a).length ≤ a.length) :
    value (2 ^ w) (productF w halves sh mul len a b) = value (2 ^ w) a * value (2 ^ w) (b.getD a)
      ∧ (productF w halves sh mul len a b).length = a.length + (b.getD a).length ∧ Limbs (2 ^ w) (productF w halves sh mul len a b) := by
  have B1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have mc : Limbs (2 ^ w) (b.getD a) := by
    cases b with
    | none => exact ha
    | some c => exact hb c rfl
  simp only [productF]
  have L := hl a.length (b.getD a).length b0 hab
  have L2 : b = none → a.length + (b.getD a).length ≤ len a.length (b.getD a).length := by
    intro e; subst e; have := hl2 a.length; simp only [Option.getD_none]; omega
  generalize len a.length (b.getD a).length = n at *
  obtain ⟨m, l, v⟩ := piecesF_right (β := 2 ^ w) (bl := (b.getD a).length) (piece := n - (b.getD a).length) B1 (value_lt mc) (by omega)
    (mul := fun p => wrappedF w halves sh mul (n + 1) n p b) (ok := fun p => b = none → p = a)
    (by
      intro p okp mp p0 pl
      have e : b.getD p = b.getD a := by
        cases b with
        | none => simp only [Option.getD_none]; exact okp rfl
        | some c => rfl
      obtain ⟨xm, xl, xv⟩ := wrappedF_whole (halves := halves) hw hs hm (n := n) mp hb (by omega) (by rw [e]; omega)
      rw [e] at xv
      exact ⟨xm, by omega, xv⟩)
    a.length (r := List.replicate (b.getD a).length 0) (a := a) (.zeros (Nat.two_pow_pos w) _) (by simp) ha (Nat.le_refl _)
    (by
      intro k hk e
      have := L2 e
      cases k with
      | zero => simp only [Nat.zero_mul, List.drop_zero]; exact List.take_of_length_le (by omega)
      | succ k =>
        exfalso; apply hk
        apply List.eq_nil_of_length_eq_zero
        have : (n - (b.getD a).length) * 1 ≤ (k + 1) * (n - (b.getD a).length) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        simp; omega)
  rw [value_zeros, Nat.zero_add] at v
  simp only [List.length_replicate, Nat.sub_self, Nat.pow_zero, Nat.one_mul] at l v
  exact ⟨v, by omega, m⟩

/-- `m.next_multiple_of(d)`. -/
def nextMultiple (m d : Nat) : Nat := (m + d - 1) / d * d

theorem nextMultiple_right {m d : Nat} (hd : 0 < d) : m ≤ nextMultiple m d ∧ nextMultiple m d + 1 ≤ m + d ∧ d ∣ nextMultiple m d := by
  simp only [nextMultiple]
  have a := Nat.div_mul_le_self (m + d - 1) d
  have b := Nat.lt_div_mul_add (a := m + d - 1) hd
  exact ⟨by omega, by omega, Nat.dvd_mul_left _ _⟩

/-- `limbs`: room for `2^k` times the product of two pieces of `n / 2^k` limbs, and so many limbs that `2^k` divides `64m`. -/
def limbsF (n k : Nat) : Nat := nextMultiple ((128 * (n / 2 ^ k) + k + 3 + 63) / 64) (max (2 ^ k / 64) 1)

/-- `shape`: `2^k` pieces for a `k` that `pick` takes of those from 4 to `most` for which `2^k` divides `n`, whichever that is, and the limbs of their
products. -/
def shapeF (pick : Nat → Nat) (fermat most n : Nat) : Option (Nat × Nat) :=
  let k := pick n
  if n < fermat ∨ k < 4 ∨ most < k ∨ ¬ 2 ^ k ∣ n then none else some (k, limbsF n k)

/-- **The shapes are such,** whichever number of pieces is taken: from 1 limb on, and for a `most` up to 61. -/
theorem shapeF_shapes {pick : Nat → Nat} {fermat most : Nat} (hF : 1 ≤ fermat) (hM : most ≤ 61) : Shapes 64 (shapeF pick fermat most) := by
  intro n k m h
  simp only [shapeF] at h
  split at h
  · exact absurd h (by simp)
  rename_i c
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hk, hm⟩ := h
  rw [hk] at c hm
  have n0 : 0 < n := by omega
  have hn : 2 ^ k ∣ n := Decidable.byContradiction (fun g => c (Or.inr (Or.inr (Or.inr g))))
  have k4 : 4 ≤ k := by omega
  have k61 : k ≤ 61 := by omega
  clear c hk
  obtain ⟨p, hpn⟩ := hn
  have K16 : 16 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) k4; simpa using this
  have pe : n / 2 ^ k = p := by rw [hpn, Nat.mul_div_cancel_left _ (by omega)]
  simp only [limbsF, pe] at hm
  have p0 : 1 ≤ p := by
    apply Nat.pos_of_ne_zero; intro z; rw [z, Nat.mul_zero] at hpn; omega
  -- the first `m`, and its rounding
  obtain ⟨m0, hm0⟩ : ∃ m0, (128 * p + k + 3 + 63) / 64 = m0 := ⟨_, rfl⟩
  have m0a : 128 * p + k + 3 ≤ 64 * m0 := by rw [← hm0]; have := Nat.lt_div_mul_add (a := 128 * p + k + 3 + 63) (b := 64) (by decide); omega
  have m0b : m0 ≤ 2 * p + 1 := by rw [← hm0]; have := Nat.div_mul_le_self (128 * p + k + 3 + 63) 64; omega
  rw [hm0] at hm
  obtain ⟨q, hq⟩ : ∃ q, max (2 ^ k / 64) 1 = q := ⟨_, rfl⟩
  rw [hq] at hm
  have q0 : 1 ≤ q := by omega
  have qK : 64 * q ≤ 2 ^ k ∨ q = 1 := by have := Nat.div_mul_le_self (2 ^ k) 64; omega
  -- `2^k` divides `64q`
  have qd : 2 ^ k ∣ 64 * q := by
    by_cases g : 6 ≤ k
    · have e : 2 ^ k = 2 ^ (k - 6) * 64 := by rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
      have : q = 2 ^ (k - 6) := by rw [← hq, e, Nat.mul_div_cancel _ (by decide)]; exact Nat.max_eq_left (Nat.one_le_two_pow)
      rw [this, e, Nat.mul_comm]; exact Nat.dvd_refl _
    · exact Nat.dvd_mul_right_of_dvd (by rw [show (64 : Nat) = 2 ^ 6 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨m1a, m1b, m1d⟩ := nextMultiple_right (m := m0) (show 0 < q by omega)
  rw [hm] at m1a m1b m1d
  refine ⟨⟨p, hpn⟩, ?_, by rw [pe]; omega, ?_, by omega, by omega⟩
  · obtain ⟨c, hc⟩ := m1d
    rw [hc, ← Nat.mul_assoc]; exact Nat.dvd_mul_right_of_dvd qd _
  · -- shorter than `n`
    have : 2 ^ k * p = (2 ^ k - 2) * p + 2 * p := by rw [← Nat.add_mul]; congr 1; omega
    have : (2 ^ k - 2) * p ≥ 2 ^ k - 2 := Nat.le_mul_of_pos_right _ (by omega)
    omega

end BigNumbers

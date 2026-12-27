import BigNumbers.Division

/-!
# Division by halves

C. Burnikel and J. Ziegler's recursive division ("Fast Recursive Division", 1998; "Divide and Conquer Division" in GMP's manual), in place: the quotient of the
highest limbs, by as many limbs of the divisor and one more, is the quotient or one more, and one product of it and the divisor's other limbs says which
(`trial`, `byTop_right`). `divideBy_right` has it for every length, whichever of the two ways is taken where. A quotient alone is found by halves in the same
way (`quotientBy_right`).

| here | in the code | as read |
|---|---|---|
| `rows`, any | `engines/slean-base/src/mag/div.rs` `by_rows` | `3c5ef7b2` |
| `bySchool` | `engines/slean-base/src/mag/div.rs` `by_school` | `2ac647a1` |
| `blocks`, `divideBy` | `engines/slean-base/src/mag/div.rs` `divide_by` | `5af933ce` |
| `byTop` | `engines/slean-base/src/mag/div.rs` `by_top` | `1f911cb7` |
| `byTop`: its `s` | `engines/slean-base/src/mag/div.rs` `by_equal_top` | `8c74c78c` |
| `byHalves`, `quotientBy` | `engines/slean-base/src/mag/div.rs` `quotient_by` | `35496c9c` |
| `needs` | `engines/slean-base/src/mag/div.rs` `scratch` | `ebdb6369` |
-/

namespace BigNumbers

/-! ## By halves -/

/-- What a division of the limbs `u` by the limbs `d` gives: what's left, as long as `d`, and the quotient, as long as `u` is longer. -/
def Divides (β : Nat) (u d : List Nat) (r : List Nat × List Nat) : Prop :=
  value β r.2 = value β u / value β d ∧ value β r.1 = value β u % value β d ∧ r.1.length = d.length ∧ r.2.length = u.length - d.length
    ∧ Limbs β r.1 ∧ Limbs β r.2

/-- A divisor that's shifted so that its top bit is set, of two limbs or more. -/
structure Shifted (β : Nat) (d : List Nat) : Prop where
  limbs : Limbs β d
  long : 2 ≤ d.length
  top : Top β (d.getD (d.length - 1) 0)

/-- `reciprocal_3by2` of the two highest limbs. -/
def inverse (β : Nat) (d : List Nat) : Nat := reciprocal3by2 β (d.getD (d.length - 1) 0) (d.getD (d.length - 2) 0)

/-- `by_digits` as it's called, for all of the quotient's limbs, and also `by_school`, which has the same steps for a divisor of a length that the compiler
knows. -/
def bySchool (β : Nat) (cut : Bool) (u d : List Nat) (v : Nat) : List Nat × List Nat :=
  byDigits β cut (d.take (d.length - 2)) (d.getD (d.length - 1) 0) (d.getD (d.length - 2) 0) v (u.length - d.length) (u.take (u.length - 2))
    (two β (u.getD (u.length - 1) 0) (u.getD (u.length - 2) 0))

/-- A number by its two highest limbs and the others. -/
theorem two_highest {β : Nat} {xs : List Nat} (h : 2 ≤ xs.length) :
    value β xs = value β (xs.take (xs.length - 2)) + β ^ (xs.length - 2) * two β (xs.getD (xs.length - 1) 0) (xs.getD (xs.length - 2) 0) := by
  have a := value_take_drop (β := β) xs (xs.length - 2)
  have l : (xs.take (xs.length - 2)).length = xs.length - 2 := by simp
  have d : xs.drop (xs.length - 2) = [xs.getD (xs.length - 2) 0, xs.getD (xs.length - 1) 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    have e : xs.length - 2 + 1 = xs.length - 1 := by omega
    simp [List.getD, List.getElem?_eq_getElem (show xs.length - 2 < xs.length by omega), List.getElem?_eq_getElem (show xs.length - 1 < xs.length by omega), e]
  rw [l, d] at a
  rw [a]; simp only [value, two]; grind

theorem getD_lt {β : Nat} {xs : List Nat} (h : Limbs β xs) (hβ : 0 < β) (i : Nat) : xs.getD i 0 < β := by
  by_cases g : i < xs.length
  · rw [List.getD, List.getElem?_eq_getElem g]; exact h _ (List.getElem_mem g)
  · rw [List.getD, List.getElem?_eq_none (by omega)]; exact hβ

/-- The highest limbs of a divisor are one, with the same inverse. -/
theorem Shifted.drop {β p : Nat} {d : List Nat} (h : Shifted β d) (hp : p + 2 ≤ d.length) : Shifted β (d.drop p) ∧ inverse β (d.drop p) = inverse β d := by
  have e {i : Nat} (hi : i < 2) : (d.drop p).getD ((d.drop p).length - (i + 1)) 0 = d.getD (d.length - (i + 1)) 0 := by
    simp only [List.getD, List.getElem?_drop, List.length_drop]
    congr 2; omega
  have e1 := e (i := 0) (by omega)
  have e2 := e (i := 1) (by omega)
  exact ⟨⟨h.limbs.drop p, by simp; omega, by rw [e1]; exact h.top⟩, by simp only [inverse]; rw [e1, e2]⟩

/-- Such a divisor has a quarter of the numbers of its length above it at most. -/
theorem Shifted.large {β : Nat} {d : List Nat} (h : Shifted β d) : β ^ (d.length - 1) ≤ value β d ∧ β ^ d.length ≤ 2 * value β d := by
  have t := two_highest (β := β) h.long
  obtain ⟨norm, lt⟩ := h.top
  have hβ : 0 < β := by omega
  have two2 := h.long
  generalize d.getD (d.length - 1) 0 = d1 at *
  generalize d.getD (d.length - 2) 0 = d0 at *
  have a : β ^ d.length ≤ 2 * (β ^ (d.length - 1) * d1) := by
    have e : β ^ d.length = β ^ (d.length - 1) * β := by rw [← Nat.pow_succ]; congr 1; omega
    rw [e, Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ norm
  have b : β ^ (d.length - 1) * d1 ≤ value β d := by
    have e : β ^ (d.length - 1) = β ^ (d.length - 2) * β := by rw [← Nat.pow_succ]; congr 1; omega
    rw [t, e]; simp only [two]; grind
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) b, by omega⟩

theorem bySchool_right {β : Nat} {u d : List Nat} (hd : Shifted β d) (hu : Limbs β u) (h : d.length ≤ u.length)
    (lt : value β u < β ^ (u.length - d.length) * value β d) : Divides β u d (bySchool β false u d (inverse β d)) := by
  have hβ : 0 < β := by have := hd.top.2; omega
  have two2 := hd.long
  have du := two_highest (β := β) (xs := u) (by omega)
  have dd := two_highest (β := β) hd.long
  have lu : (u.take (u.length - 2)).length = u.length - 2 := by simp
  have ld : (d.take (d.length - 2)).length = d.length - 2 := by simp
  have r := byDigits_right hd.top (getD_lt hd.limbs hβ (d.length - 2)) (hd.limbs.take (d.length - 2)) (u.length - d.length)
    (us := u.take (u.length - 2)) (top := two β (u.getD (u.length - 1) 0) (u.getD (u.length - 2) 0)) (by rw [lu, ld]; omega) (hu.take _) (by
      rw [lu, ld, ← du, ← dd]; exact lt)
  simp only at r
  rw [lu, ld, ← du, ← dd] at r
  obtain ⟨q, r, a, b, c, e⟩ := r
  simp only [bySchool, inverse]
  exact ⟨q, r, by omega, b, c, e⟩

/-- `by_top`, which has the highest limbs divided by `f` (that's `divide_by`; `by_equal_top` is the choice between it and the largest limbs), and products by
`mul`. -/
def byTop (β : Nat) (f : List Nat → List Nat → List Nat × List Nat) (mul : List Nat → List Nat → List Nat) (u d : List Nat) : List Nat × List Nat :=
  let k := u.length - d.length
  let p := d.length - k - 1
  let low := d.take p
  let high := d.drop p
  let t := u.drop p
  let s := if cmpMag (t.drop k) high = .lt then (f t high, false)
    else let a := sum β (t.take k ++ List.replicate (high.length - k) 0) high; ((a.1, List.replicate k (β - 1)), a.2)
  let x := difference β (u.take p ++ s.1.1) (mul s.1.2 low)
  if x.2 && !s.2 then ((sum β x.1 d).1, (difference β s.1.2 [1]).1) else (x.1, s.1.2)

/-- What's taken from the products: that they are right (`products_are_the_schoolbooks`). -/
def Multiplies (β : Nat) (mul : List Nat → List Nat → List Nat) : Prop :=
  ∀ a b, Limbs β a → Limbs β b → value β (mul a b) = value β a * value β b ∧ (mul a b).length = a.length + b.length ∧ Limbs β (mul a b)

theorem byTop_right {β : Nat} {f : List Nat → List Nat → List Nat × List Nat} {mul : List Nat → List Nat → List Nat} {u d : List Nat}
    (hm : Multiplies β mul) (hd : Shifted β d) (hu : Limbs β u) (h : d.length < u.length) (hk : u.length < 2 * d.length)
    (lt : value β u < β ^ (u.length - d.length) * value β d)
    (hf : let p := d.length - (u.length - d.length) - 1
      value β (u.drop p) < β ^ (u.length - d.length) * value β (d.drop p) → Divides β (u.drop p) (d.drop p) (f (u.drop p) (d.drop p))) :
    Divides β u d (byTop β f mul u d) := by
  have hβ : 1 < β := by have := hd.top; simp only [Top] at this; omega
  have two2 := hd.long
  generalize hkk : u.length - d.length = k at *
  generalize hpp : d.length - k - 1 = p at *
  simp only at hf
  have hd' := (hd.drop (p := p) (by omega)).1
  have large := hd'.large.1
  have lh : (d.drop p).length = k + 1 := by simp; omega
  have ll : (d.take p).length = p := by simp; omega
  have lt' : (u.drop p).length = k + (k + 1) := by simp; omega
  have lw : (u.take p).length = p := by simp; omega
  have dcut := value_take_drop (β := β) d p
  have ucut := value_take_drop (β := β) u p
  have vl := value_lt (hd.limbs.take p)
  have vw := value_lt (hu.take p)
  rw [ll] at dcut vl; rw [lw] at ucut vw
  rw [lh, Nat.add_sub_cancel] at large
  have hS : 0 < β ^ p := Nat.pow_pos (by omega)
  have hB : 0 < β ^ k := Nat.pow_pos (by omega)
  have hn : β ^ d.length = β ^ p * β ^ (k + 1) := by rw [← Nat.pow_add]; congr 1; omega
  -- the highest limbs' quotient, or the largest limbs there are
  obtain ⟨r, q, over, es, qlt, hT, hr, lr, lq, mr, mq⟩ : ∃ r q over, (if cmpMag ((u.drop p).drop k) (d.drop p) = .lt then (f (u.drop p) (d.drop p), false)
      else let a := sum β ((u.drop p).take k ++ List.replicate ((d.drop p).length - k) 0) (d.drop p); ((a.1, List.replicate k (β - 1)), a.2)) = ((r, q), over)
      ∧ value β q < β ^ k ∧ value β (u.drop p) = value β q * value β (d.drop p) + (value β r + β ^ (k + 1) * over.toNat)
      ∧ (value β r + β ^ (k + 1) * over.toNat < value β (d.drop p) ∨ value β q + 1 = β ^ k) ∧ r.length = k + 1 ∧ q.length = k ∧ Limbs β r ∧ Limbs β q := by
    have lk : ((u.drop p).take k).length = k := by simp; omega
    have cut := value_take_drop (β := β) (u.drop p) k
    rw [lk] at cut
    have vk := value_lt ((hu.drop p).take k)
    rw [lk] at vk
    have order := cmpMag_same (β := β) (a := (u.drop p).drop k) (b := d.drop p) (by simp; omega) ((hu.drop p).drop k) (hd.limbs.drop p)
    rw [order]
    by_cases g : value β ((u.drop p).drop k) < value β (d.drop p)
    · have pre : value β (u.drop p) < β ^ k * value β (d.drop p) := by
        have := Nat.mul_le_mul_left (β ^ k) g
        rw [Nat.mul_succ] at this; omega
      obtain ⟨q, r, a, b, c, e⟩ := hf pre
      have H0 : 0 < value β (d.drop p) := by omega
      refine ⟨_, _, false, by simp only [Nat.compare_eq_lt, g, ite_true], ?_, ?_, .inl ?_, a.trans lh, b.trans (by omega), c, e⟩
      · rw [q, Nat.div_lt_iff_lt_mul H0]; exact pre
      · rw [q, r]; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]; exact (Nat.div_add_mod' _ _).symm
      · rw [r]; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]; exact Nat.mod_lt _ H0
    · -- then they are the divisor's
      have e : value β ((u.drop p).drop k) = value β (d.drop p) := by
        apply Nat.le_antisymm _ (Nat.le_of_not_lt g)
        apply Nat.le_of_lt_add_one
        apply Nat.lt_of_mul_lt_mul_left (a := β ^ k)
        apply Nat.lt_of_mul_lt_mul_left (a := β ^ p)
        have a : β ^ k * value β d ≤ β ^ k * (β ^ p * (value β (d.drop p) + 1)) := by
          apply Nat.mul_le_mul_left; rw [Nat.mul_succ]; omega
        have b : β ^ p * (β ^ k * (value β (d.drop p) + 1)) = β ^ k * (β ^ p * (value β (d.drop p) + 1)) := by grind
        have c : β ^ p * (β ^ k * value β ((u.drop p).drop k)) ≤ value β u := by
          rw [ucut, cut, Nat.mul_add]; omega
        rw [b]; omega
      have lz : ((u.drop p).take k ++ List.replicate ((d.drop p).length - k) 0).length = k + 1 := by simp [lh]; omega
      have mz : Limbs β ((u.drop p).take k ++ List.replicate ((d.drop p).length - k) 0) := Limbs.append.2 ⟨(hu.drop p).take k, .zeros (by omega) _⟩
      have vz : value β ((u.drop p).take k ++ List.replicate ((d.drop p).length - k) 0) = value β ((u.drop p).take k) := by
        rw [value_append, value_zeros, Nat.mul_zero, Nat.add_zero]
      obtain ⟨s1, s2, s3⟩ := sum_right hβ (by rw [lz, lh]; omega) mz (hd.limbs.drop p)
      rw [lz, vz] at s1
      have mx := value_max (β := β) (by omega) k
      refine ⟨_, _, _, by simp only [Nat.compare_eq_lt, g, ite_false]; rfl, by omega, ?_, .inr mx, s2.trans lz, by simp, s3, .max (by omega) k⟩
      rw [s1, cut, e]
      have : value β (List.replicate k (β - 1)) * value β (d.drop p) + value β (d.drop p) = β ^ k * value β (d.drop p) := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, mx]
      omega
  simp only [byTop, hkk, hpp]
  rw [es]
  simp only
  obtain ⟨m1, m2, m3⟩ := hm q (d.take p) mq (hd.limbs.take p)
  rw [lq, ll] at m2
  have lx : (u.take p ++ r).length = d.length := by simp [lr]; omega
  have mx : Limbs β (u.take p ++ r) := Limbs.append.2 ⟨hu.take p, mr⟩
  have vx : value β (u.take p ++ r) = value β (u.take p) + β ^ p * value β r := by rw [value_append, lw]
  obtain ⟨x1, x2, x3⟩ := difference_right hβ (show (mul q (d.take p)).length ≤ (u.take p ++ r).length by omega) mx m3
  have xb := difference_borrow hβ (show (mul q (d.take p)).length ≤ (u.take p ++ r).length by omega) mx m3
  generalize difference β (u.take p ++ r) (mul q (d.take p)) = x at *
  rw [lx, vx, m1, hn] at x1
  rw [vx, m1] at xb
  rw [lx] at x2
  have vx1 := value_lt x3
  rw [x2, hn] at vx1
  have step := trial dcut ucut vl vw large hT qlt hr lt
  have Dlt := value_lt hd.limbs
  rw [hn] at Dlt
  have nD : value β u % value β d < value β d := Nat.mod_lt _ (by have := hd.large.1; have := Nat.pow_pos (n := d.length - 1) (show 0 < β by omega); omega)
  simp only [Divides, hkk]
  generalize value β (d.take p) = L at *
  generalize value β (d.drop p) = H at *
  generalize value β (u.take p) = W at *
  generalize value β u / value β d = Q at *
  generalize value β u % value β d = M at *
  generalize hR : value β r + β ^ (k + 1) * over.toNat = R at *
  have small : value β q * L < β ^ p * β ^ (k + 1) := by
    have a : value β q * L ≤ β ^ k * L := Nat.mul_le_mul_right _ (Nat.le_of_lt qlt)
    have b : β ^ k * (L + 1) ≤ β ^ k * β ^ p := Nat.mul_le_mul_left _ vl
    have c : β ^ k * β ^ p ≤ β ^ p * β ^ (k + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.mul_succ] at b; omega
  by_cases neg : W + β ^ p * R < value β q * L
  · -- it was one more
    have ov : over = false := by
      cases over
      · rfl
      · simp only [Bool.toNat_true, Nat.mul_one] at hR
        have : β ^ p * β ^ (k + 1) ≤ β ^ p * R := Nat.mul_le_mul_left _ (by omega)
        omega
    subst ov
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hR
    subst hR
    obtain ⟨o, o'⟩ := step.2 neg
    have b := xb.2 neg
    rw [b, Bool.toNat_true, Nat.mul_one] at x1
    simp only [b, Bool.not_false, Bool.and_self, ite_true]
    obtain ⟨y1, y2, y3⟩ := sum_right hβ (show d.length ≤ x.1.length by omega) x3 hd.limbs
    rw [x2, hn] at y1
    rw [x2] at y2
    have vy := value_lt y3
    rw [y2, hn] at vy
    have q0 : q ≠ [] := by intro z; rw [z] at o; simp [value] at o
    have l1 : [1].length ≤ q.length := List.length_pos_iff.2 q0
    have m1 : Limbs β [1] := Limbs.cons.2 ⟨hβ, .nil⟩
    obtain ⟨z1, z2, z3⟩ := difference_right hβ l1 mq m1
    have zb := difference_borrow hβ l1 mq m1
    have v1 : value β [1] = 1 := by simp [value]
    rw [v1] at z1 zb
    have nb : (difference β q [1]).2 = false := by
      cases c : (difference β q [1]).2
      · rfl
      · have := zb.1 c; omega
    rw [nb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at z1
    refine ⟨by omega, ?_, y2, z2.trans lq, y3, z3⟩
    -- the sum is what's left, which has room above it for nothing
    cases c : (sum β x.1 d).2
    · rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at y1; omega
    · rw [c, Bool.toNat_true, Nat.mul_one] at y1; omega
  · -- it was right
    obtain ⟨o, o'⟩ := step.1 (Nat.le_of_not_lt neg)
    cases over
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hR
      subst hR
      have nb : x.2 = false := by
        cases c : x.2
        · rfl
        · exact absurd (xb.1 c) neg
      rw [nb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at x1
      simp only [nb, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ⟨o.symm, by omega, x2, lq, x3, mq⟩
    · simp only [Bool.toNat_true, Nat.mul_one] at hR
      have e : β ^ p * R = β ^ p * value β r + β ^ p * β ^ (k + 1) := by rw [← hR, Nat.mul_add]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      refine ⟨o.symm, ?_, x2, lq, x3, mq⟩
      cases c : x.2
      · rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at x1; omega
      · rw [c, Bool.toNat_true, Nat.mul_one] at x1; omega

/-- `divide_by`'s loop: `i` limbs of the quotient are left to be found, as many at once by `g` as half of the divisor has, and what's left by a division by
that first. -/
def blocks (g : List Nat → List Nat × List Nat) (half : Nat) : (fuel : Nat) → (i : Nat) → (u : List Nat) → List Nat × List Nat
  | fuel + 1, i + 1, u =>
    let b := if (i + 1) % half = 0 then half else (i + 1) % half
    let s := g (u.drop (i + 1 - b))
    let more := blocks g half fuel (i + 1 - b) (u.take (i + 1 - b) ++ s.1)
    (more.1, more.2 ++ s.2)
  | _, _, u => (u, [])

theorem blocks_right {β half : Nat} {g : List Nat → List Nat × List Nat} {d : List Nat} (hd : Shifted β d) (h0 : 0 < half)
    (hg : ∀ w, Limbs β w → d.length < w.length → w.length ≤ d.length + half → value β w < β ^ (w.length - d.length) * value β d → Divides β w d (g w))
    (fuel i : Nat) {u : List Nat} (hf : i ≤ fuel) (h : u.length = d.length + i) (hu : Limbs β u) (lt : value β u < β ^ i * value β d) :
    Divides β u d (blocks g half fuel i u) := by
  have hβ : 0 < β := by have := hd.top.2; omega
  have D0 : 0 < value β d := by have := hd.large.1; have := Nat.pow_pos (n := d.length - 1) hβ; omega
  induction fuel generalizing i u with
  | zero =>
    have : i = 0 := by omega
    subst this
    rw [Nat.pow_zero, Nat.one_mul] at lt
    exact ⟨(Nat.div_eq_of_lt lt).symm, (Nat.mod_eq_of_lt lt).symm, h, by simp [blocks, h], hu, .nil⟩
  | succ fuel ih => cases i with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at lt
      exact ⟨(Nat.div_eq_of_lt lt).symm, (Nat.mod_eq_of_lt lt).symm, h, by simp [blocks, h], hu, .nil⟩
    | succ i =>
      obtain ⟨b1, b2, b3⟩ : 0 < (if (i + 1) % half = 0 then half else (i + 1) % half) ∧ (if (i + 1) % half = 0 then half else (i + 1) % half) ≤ half
          ∧ (if (i + 1) % half = 0 then half else (i + 1) % half) ≤ i + 1 := by
        have m := Nat.mod_lt (i + 1) h0
        have n := Nat.mod_le (i + 1) half
        split
        · rename_i z
          exact ⟨h0, Nat.le_refl _, Nat.le_of_dvd (Nat.succ_pos i) (Nat.dvd_of_mod_eq_zero z)⟩
        · omega
      simp only [blocks]
      generalize (if (i + 1) % half = 0 then half else (i + 1) % half) = b at *
      obtain ⟨j, hj⟩ : ∃ j, i + 1 - b = j := ⟨_, rfl⟩
      rw [hj]
      have lt' : (u.take j).length = j := by simp; omega
      have ld : (u.drop j).length = d.length + b := by simp; omega
      have cut := value_take_drop (β := β) u j
      rw [lt'] at cut
      have vt := value_lt (hu.take j)
      rw [lt'] at vt
      have hS : 0 < β ^ j := Nat.pow_pos hβ
      have pow : β ^ (i + 1) = β ^ j * β ^ b := by rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨q, r, l1, l2, m1, m2⟩ := hg (u.drop j) (hu.drop j) (by omega) (by omega) (by
        rw [ld, Nat.add_sub_cancel_left]
        apply Nat.lt_of_mul_lt_mul_left (a := β ^ j)
        rw [← Nat.mul_assoc, ← pow]; omega)
      generalize g (u.drop j) = s at *
      have nD := Nat.mod_lt (value β (u.drop j)) D0
      have e := Nat.div_add_mod' (value β (u.drop j)) (value β d)
      have new : value β (u.take j ++ s.1) = value β (u.take j) + β ^ j * (value β (u.drop j) % value β d) := by rw [value_append, lt', r]
      obtain ⟨q', r', c1, c2, c3, c4⟩ := ih j (u := u.take j ++ s.1) (by omega) (by simp [l1]; omega) (Limbs.append.2 ⟨hu.take j, m1⟩) (by
        have := Nat.mul_le_mul_left (β ^ j) nD
        rw [Nat.mul_succ] at this
        rw [new]; omega)
      generalize blocks g half fuel j (u.take j ++ s.1) = more at *
      rw [new] at q' r'
      have lm : more.2.length = j := by rw [c2]; simp [l1]; omega
      obtain ⟨o, o'⟩ := compose (D := value β d) (U := value β u) (U2 := value β (u.take j) + β ^ j * (value β (u.drop j) % value β d))
        (q := value β (u.drop j) / value β d) (S := β ^ j) (by
          have : β ^ j * value β (u.drop j) = β ^ j * (value β (u.drop j) / value β d * value β d) + β ^ j * (value β (u.drop j) % value β d) := by
            rw [← Nat.mul_add, e]
          rw [cut, this]; grind) D0
      refine ⟨?_, by rw [r', o'], c1, by simp [lm, l2]; omega, c3, Limbs.append.2 ⟨c4, m2⟩⟩
      rw [value_append, lm, q', q, o]

/-- `divide_by`, for a divisor with the inverse `v`: by rows where `rows` says so, whatever it says, and otherwise by halves, each of them found by the
higher half of the divisor in the same way. (`depth` is how often that may be; where it's nothing the rows are right, too.) -/
def divideBy (β : Nat) (rows long : Nat → Nat → Bool) (far : List Nat → List Nat → List Nat × List Nat) (mul : List Nat → List Nat → List Nat) (v : Nat) :
    (depth : Nat) → (u d : List Nat) → List Nat × List Nat
  | 0, u, d => bySchool β false u d v
  | depth + 1, u, d =>
    if rows d.length (u.length - d.length) then bySchool β false u d v
    else if long d.length (u.length - d.length) then far u d
    else blocks (fun w => if rows d.length (w.length - d.length) then bySchool β false w d v else byTop β (divideBy β rows long far mul v depth) mul w d)
      ((d.length + 1) / 2) (u.length - d.length) (u.length - d.length) u

/-- What `divide_by` does, as the others need it. -/
def Right (β : Nat) (f : List Nat → List Nat → List Nat × List Nat) : Prop :=
  ∀ u d, Shifted β d → Limbs β u → d.length ≤ u.length → value β u < β ^ (u.length - d.length) * value β d → Divides β u d (f u d)

/-- That for some lengths. -/
def RightFor (β : Nat) (lengths : Nat → Nat → Bool) (f : List Nat → List Nat → List Nat × List Nat) : Prop :=
  ∀ u d, lengths d.length (u.length - d.length) = true → Shifted β d → Limbs β u → d.length ≤ u.length →
    value β u < β ^ (u.length - d.length) * value β d → Divides β u d (f u d)

/-- **`divide_by` divides,** whatever the lengths are at which another way begins, if `far` does (`by_inverse`), where it's taken. -/
theorem divideBy_right {β : Nat} (rows long : Nat → Nat → Bool) {far : List Nat → List Nat → List Nat × List Nat} (hfar : RightFor β long far)
    {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul) (depth : Nat) {u d : List Nat}
    (hd : Shifted β d) (hu : Limbs β u) (h : d.length ≤ u.length) (lt : value β u < β ^ (u.length - d.length) * value β d) :
    Divides β u d (divideBy β rows long far mul (inverse β d) depth u d) := by
  induction depth generalizing u d with
  | zero => exact bySchool_right hd hu h lt
  | succ depth ih =>
    simp only [divideBy]
    split
    · exact bySchool_right hd hu h lt
    split
    · exact hfar u d (by assumption) hd hu h lt
    · have two2 := hd.long
      refine blocks_right hd (by omega) ?_ (u.length - d.length) (u.length - d.length) (Nat.le_refl _) (by omega) hu lt
      intro w hw l1 l2 lt'
      split
      · exact bySchool_right hd hw (by omega) lt'
      · refine byTop_right hm hd hw l1 (by omega) lt' ?_
        intro _ pre
        obtain ⟨hd', iv⟩ := hd.drop (p := d.length - (w.length - d.length) - 1) (by omega)
        rw [← iv]
        have l3 : (w.drop (d.length - (w.length - d.length) - 1)).length - (d.drop (d.length - (w.length - d.length) - 1)).length = w.length - d.length := by
          simp; omega
        exact ih hd' (hw.drop (d.length - (w.length - d.length) - 1)) (by simp only [List.length_drop]; omega) (by rw [l3]; exact pre)

/-- How many limbs of room `divide_by` takes for its products: `by_top`, which is asked for any number `b` of limbs up to half of the divisor's, takes one less
than the divisor has, and before that, in the same place, what the division by the `b + 1` highest ones takes. -/
def needs (rows long : Nat → Nat → Bool) : (depth : Nat) → (n k : Nat) → Nat
  | 0, _, _ => 0
  | depth + 1, n, k =>
    if rows n k || long n k then 0
    else (List.range' 1 ((n + 1) / 2)).foldl (fun most b => max most (if rows n b then 0 else max (n - 1) (needs rows long depth (b + 1) b))) 0

/-- **`scratch` is enough:** no room where the rows are taken, and otherwise as much as the divisor has limbs. -/
theorem needs_right (rows long : Nat → Nat → Bool) (depth : Nat) {n k : Nat} (h : 2 ≤ n) : needs rows long depth n k ≤ if rows n k then 0 else n := by
  induction depth generalizing n k with
  | zero => simp [needs]
  | succ depth ih =>
    simp only [needs]
    split
    · exact Nat.zero_le _
    · rename_i no
      have no : ¬rows n k = true := fun h => no (by simp [h])
      simp only [no, Bool.false_eq_true, ite_false]
      have fold (bs : List Nat) (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ (n + 1) / 2) (most : Nat) (hm : most ≤ n) :
          bs.foldl (fun most b => max most (if rows n b then 0 else max (n - 1) (needs rows long depth (b + 1) b))) most ≤ n := by
        induction bs generalizing most with
        | nil => exact hm
        | cons b bs step =>
          obtain ⟨hb, hs⟩ := List.forall_mem_cons.1 hb
          refine step hs _ (Nat.max_le.2 ⟨hm, ?_⟩)
          split
          · omega
          · have := ih (n := b + 1) (k := b) (by omega)
            refine Nat.max_le.2 ⟨by omega, ?_⟩
            split at this <;> omega
      exact fold _ (fun b hb => by have := List.mem_range'_1.1 hb; omega) 0 (by omega)

/-! ## The quotient alone, by halves -/

theorem Near.more {D U q t c c' E : Nat} (h : Near D U q t c E) (hc : c ≤ c') : Near D U q t c' E :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)⟩

/-- `quotient_by`'s loop: `i` limbs of the quotient are left to be found, all but `step i` of them now by `f` (that's `divide_by`), by as many limbs of the
divisor as `i` and one more, as long as `i` isn't below `cuts`; the last ones by `last`. (`by_inverse`'s loop is this one, too.) -/
def byHalves (β cuts : Nat) (step : Nat → Nat) (f : List Nat → List Nat → List Nat × List Nat) (last : List Nat → List Nat × List Nat) (d : List Nat) :
    (fuel : Nat) → (i : Nat) → (u : List Nat) → List Nat × List Nat
  | 0, _, u => last u
  | fuel + 1, i, u =>
    if i < cuts then last u else
    let p := d.length - (i + 1)
    if (cmpMag (u.drop (i + p)) (d.drop p)).isGE then (u.take (d.length - 1) ++ [0], List.replicate i (β - 1))
    else
      let j := step i
      let s := f (u.drop (j + p)) (d.drop p)
      let more := byHalves β cuts step f last d fuel j (u.take (j + p) ++ s.1)
      (more.1, more.2 ++ s.2)

/-- What a function does that finds a quotient alone, from the highest limbs `u` and `d` of two numbers, of which the others are `α` and `δ0`, below `P0`: the
quotient is near the right one, and the remainder's highest limb says how near. -/
def Finds (β : Nat) (u d : List Nat) (r : List Nat × List Nat) : Prop :=
  ∀ P0 α δ0, α < P0 → δ0 < P0 → (P0 = 1 ∨ u.length < 2 * d.length) →
    α + P0 * value β u < β ^ (u.length - d.length) * (δ0 + P0 * value β d) →
    Near (δ0 + P0 * value β d) (α + P0 * value β u) (value β r.2) (r.1.getD (d.length - 1) 0) (u.length - d.length) (P0 * β ^ (d.length - 1))
      ∧ r.1.length = d.length ∧ r.2.length = u.length - d.length ∧ Limbs β r.2

/-- `by_digits` with `CUT`, for whole numbers. -/
theorem bySchool_cut {β : Nat} {u d : List Nat} (hd : Shifted β d) (hu : Limbs β u) (h : d.length ≤ u.length) :
    Finds β u d (bySchool β true u d (inverse β d)) := by
  intro P0 α δ0 hα hδ0 hP lt
  have hβ : 0 < β := by have := hd.top.2; omega
  have two2 := hd.long
  have du := two_highest (β := β) (xs := u) (by omega)
  have dd := two_highest (β := β) hd.long
  have lu : (u.take (u.length - 2)).length = u.length - 2 := by simp
  have ld : (d.take (d.length - 2)).length = d.length - 2 := by simp
  have r := byDigits_cut hd.top (getD_lt hd.limbs hβ (d.length - 2)) (hd.limbs.take (d.length - 2)) hα hδ0 (u.length - d.length)
    (us := u.take (u.length - 2)) (top := two β (u.getD (u.length - 1) 0) (u.getD (u.length - 2) 0)) (by rw [ld]; omega) (by rw [lu, ld]; omega)
    (hu.take _) (by rw [lu, ld, ← du, ← dd]; exact lt)
  simp only at r
  rw [lu, ld, ← du, ← dd, show d.length - 2 + 1 = d.length - 1 by omega] at r
  obtain ⟨n, a, b, c⟩ := r
  simp only [bySchool, inverse]
  exact ⟨n, by omega, b, c⟩

/-- Without any limb left to be found, what's there is what's left. -/
theorem finds_none {β : Nat} {u d : List Nat} (h : u.length = d.length) (d0 : 0 < d.length) : Finds β u d (u, []) := by
  intro P0 α δ0 _ _ _ lt
  have cut := value_take_drop (β := β) u (d.length - 1)
  have l : (u.take (d.length - 1)).length = d.length - 1 := by simp; omega
  have top : value β (u.drop (d.length - 1)) = u.getD (d.length - 1) 0 := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega), List.getD, List.getElem?_eq_getElem (by omega)]
    simp [value]
  rw [l, top] at cut
  rw [show u.length - d.length = 0 by omega] at lt ⊢
  rw [Nat.pow_zero, Nat.one_mul] at lt
  refine ⟨⟨by simpa [value] using lt, ?_⟩, h, rfl, .nil⟩
  simp only [value, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  have : u.getD (d.length - 1) 0 * (P0 * β ^ (d.length - 1)) ≤ P0 * value β u := by
    have g : u.getD (d.length - 1) 0 * (P0 * β ^ (d.length - 1)) = P0 * (β ^ (d.length - 1) * u.getD (d.length - 1) 0) := by grind
    rw [g]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The loop finds a quotient,** whatever the steps are, if `f` divides by the highest limbs of `d` and `last` finds what's left; both only for the numbers of
limbs left that there are on the way (`ok`). -/
theorem byHalves_right {β cuts : Nat} {step : Nat → Nat} {f : List Nat → List Nat → List Nat × List Nat} {last : List Nat → List Nat × List Nat} {d : List Nat}
    (hd : Shifted β d) (hc : 1 ≤ cuts) {ok : Nat → Prop} (hs : ∀ i, ok i → cuts ≤ i → step i < i ∧ ok (step i))
    (hf : ∀ i u, ok i → cuts ≤ i → Limbs β u → u.length = d.length - (d.length - (i + 1)) + (i - step i) →
      value β u < β ^ (i - step i) * value β (d.drop (d.length - (i + 1))) → Divides β u (d.drop (d.length - (i + 1))) (f u (d.drop (d.length - (i + 1)))))
    (hl : ∀ i u, ok i → i < cuts → Limbs β u → u.length = d.length + i → Finds β u d (last u))
    (fuel i : Nat) (fi : i ≤ fuel) (oi : ok i) {u : List Nat} (hu : Limbs β u) (h : u.length = d.length + i) :
    Finds β u d (byHalves β cuts step f last d fuel i u) := by
  have hβ : 0 < β := by have := hd.top.2; omega
  have two2 := hd.long
  intro P0 α δ0 hα hδ0 hP lt
  have li : u.length - d.length = i := by omega
  rw [li] at lt ⊢
  replace hP : P0 = 1 ∨ i < d.length := by omega
  have base {i : Nat} {u : List Nat} (oi : ok i) (hi : i < cuts) (hu : Limbs β u) (h : u.length = d.length + i) (hP : P0 = 1 ∨ i < d.length)
      (lt : α + P0 * value β u < β ^ i * (δ0 + P0 * value β d)) :
      Near (δ0 + P0 * value β d) (α + P0 * value β u) (value β (last u).2) ((last u).1.getD (d.length - 1) 0) i (P0 * β ^ (d.length - 1))
        ∧ (last u).1.length = d.length ∧ (last u).2.length = i ∧ Limbs β (last u).2 := by
    have li : u.length - d.length = i := by omega
    have r := hl i u oi hi hu h P0 α δ0 hα hδ0 (by omega) (by rw [li]; exact lt)
    rw [li] at r; exact r
  clear li
  induction fuel generalizing i u with
  | zero => simp only [byHalves]; exact base oi (by omega) hu h hP lt
  | succ fuel ih =>
    simp only [byHalves]
    split
    · exact base oi (by assumption) hu h hP lt
    · rename_i hi
      have hpn : (P0 = 1 ∧ d.length - (i + 1) = 0) ∨ i + (d.length - (i + 1)) = d.length - 1 := by omega
      have hp : d.length - (i + 1) + 2 ≤ d.length := by omega
      have hf := hf i
      have hs := hs i oi (by omega)
      generalize d.length - (i + 1) = p at *
      obtain ⟨hd', iv⟩ := hd.drop (p := p) hp
      have hP0 : 0 < P0 := by omega
      -- the divisor's limbs that are looked at, and the others
      have dsplit := value_take_drop (β := β) d p
      have ltake : (d.take p).length = p := by simp; omega
      have vδ := value_lt (hd.limbs.take p)
      rw [ltake] at dsplit vδ
      generalize hδ : value β (d.take p) = δ at *
      have hD : δ0 + P0 * value β d = δ0 + P0 * δ + β ^ p * P0 * value β (d.drop p) := by rw [dsplit]; grind
      have hδ' : δ0 + P0 * δ < β ^ p * P0 := by
        have : P0 * (δ + 1) ≤ P0 * β ^ p := Nat.mul_le_mul_left _ vδ
        rw [Nat.mul_succ] at this
        rw [Nat.mul_comm (β ^ p)]; omega
      -- and what isn't looked at counts for less than one of the highest limb
      have out {q s : Nat} (hq : q * s ≤ β ^ i) : q * s * (δ0 + P0 * δ) ≤ P0 * β ^ (d.length - 1) := by
        rcases hpn with ⟨z, z'⟩ | z
        · subst z; subst z'
          have : δ = 0 := by simpa using vδ
          subst this
          have : δ0 = 0 := by omega
          subst this; simp
        · have b := Nat.mul_le_mul hq (Nat.le_of_lt hδ')
          have c : β ^ i * (β ^ p * P0) = P0 * β ^ (d.length - 1) := by rw [← z, Nat.pow_add]; grind
          rw [← c]; exact b
      have order := cmpMag_same (β := β) (a := u.drop (i + p)) (b := d.drop p) (by simp; omega) (hu.drop _) hd'.limbs
      rw [order]
      have cut (j : Nat) (hj : j ≤ i) : value β u = value β (u.take (j + p)) + β ^ (j + p) * value β (u.drop (j + p)) ∧ (u.take (j + p)).length = j + p
          ∧ value β (u.take (j + p)) < β ^ (j + p) := by
        have a := value_take_drop (β := β) u (j + p)
        have l : (u.take (j + p)).length = j + p := by simp; omega
        have v := value_lt (hu.take (j + p))
        rw [l] at a v
        exact ⟨a, l, v⟩
      by_cases fill : value β (d.drop p) ≤ value β (u.drop (i + p))
      · -- the largest limbs
        have c : (compare (value β (u.drop (i + p))) (value β (d.drop p))).isGE = true := by simp [Nat.isGE_compare, fill]
        simp only [c, ite_true]
        have big : β ^ i * (β ^ p * P0) * value β (d.drop p) ≤ α + P0 * value β u := by
          obtain ⟨a, _, _⟩ := cut i (Nat.le_refl _)
          have b := Nat.mul_le_mul_left P0 (Nat.mul_le_mul_left (β ^ (i + p)) fill)
          have e : β ^ i * (β ^ p * P0) * value β (d.drop p) = P0 * (β ^ (i + p) * value β (d.drop p)) := by rw [Nat.pow_add]; grind
          rw [e, a, Nat.mul_add P0]; omega
        have near := Near.largest (c := i) (E := P0 * β ^ (d.length - 1)) hD big lt (Nat.pow_pos hβ) (by simpa using out (q := 1) (s := β ^ i) (by simp)) (by omega)
        have ltk : (u.take (d.length - 1)).length = d.length - 1 := by simp; omega
        refine ⟨?_, by simp [ltk]; omega, by simp, .max hβ _⟩
        have g : (u.take (d.length - 1) ++ [0]).getD (d.length - 1) 0 = 0 := by
          rw [List.getD, List.getElem?_append_right (by omega), ltk, Nat.sub_self]; rfl
        have mx := value_max hβ i
        have : value β (List.replicate i (β - 1)) = β ^ i - 1 := by omega
        rw [g, this]; exact near
      · -- half of the limbs
        have c : (compare (value β (u.drop (i + p))) (value β (d.drop p))).isGE = false := by
          rw [Nat.compare_eq_lt.2 (Nat.lt_of_not_le fill)]; rfl
        simp only [c, Bool.false_eq_true, ite_false]
        obtain ⟨less, oj⟩ := hs
        generalize step i = j at *
        obtain ⟨a, lt', vt⟩ := cut j (by omega)
        have lw : (u.drop (j + p)).length - (d.drop p).length = i - j := by simp; omega
        have small : value β (u.drop (j + p)) < β ^ (i - j) * value β (d.drop p) := by
          have b := value_take_drop (β := β) (u.drop (j + p)) (i - j)
          have l : ((u.drop (j + p)).take (i - j)).length = i - j := by simp; omega
          have v := value_lt ((hu.drop (j + p)).take (i - j))
          rw [l, List.drop_drop, show j + p + (i - j) = i + p by omega] at b
          rw [l] at v
          have := Nat.mul_le_mul_left (β ^ (i - j)) (Nat.lt_of_not_le fill)
          rw [Nat.mul_succ] at this; omega
        obtain ⟨q, r, l1, l2, m1, m2⟩ := hf (u.drop (j + p)) oi (by omega) (hu.drop _) (by simp; omega) small
        generalize f (u.drop (j + p)) (d.drop p) = s at *
        have H0 : 0 < value β (d.drop p) := by omega
        have nD := Nat.mod_lt (value β (u.drop (j + p))) H0
        have e := Nat.div_add_mod' (value β (u.drop (j + p))) (value β (d.drop p))
        have l' : (u.take (j + p) ++ s.1).length = d.length + j := by simp only [List.length_append, lt', l1, List.length_drop]; omega
        have new : value β (u.take (j + p) ++ s.1) = value β (u.take (j + p)) + β ^ j * β ^ p * (value β (u.drop (j + p)) % value β (d.drop p)) := by
          rw [value_append, lt', r, Nat.pow_add]
        have low' : α + P0 * value β (u.take (j + p)) < β ^ j * (β ^ p * P0) := by
          have a : P0 * (value β (u.take (j + p)) + 1) ≤ P0 * β ^ (j + p) := Nat.mul_le_mul_left _ vt
          have b : β ^ j * (β ^ p * P0) = P0 * β ^ (j + p) := by rw [Nat.pow_add]; grind
          rw [Nat.mul_succ] at a
          rw [b]; omega
        have new' : α + P0 * value β (u.take (j + p) ++ s.1)
            = α + P0 * value β (u.take (j + p)) + β ^ j * (β ^ p * P0) * (value β (u.drop (j + p)) % value β (d.drop p)) := by rw [new]; grind
        obtain ⟨near, c1, c2, c4⟩ := ih j (by omega) oj (Limbs.append.2 ⟨hu.take (j + p), m1⟩) l' (by rw [new']; exact less_left hD nD low') (by omega)
        generalize byHalves β cuts step f last d fuel j (u.take (j + p) ++ s.1) = more at *
        rw [new'] at near
        refine ⟨?_, c1, by simp [c2, l2]; omega, Limbs.append.2 ⟨c4, m2⟩⟩
        have w : value β (more.2 ++ s.2) = value β more.2 + β ^ j * (value β (u.drop (j + p)) / value β (d.drop p)) := by rw [value_append, c2, q]
        rw [w]
        refine Near.more (Near.compose hD e.symm (by rw [a, Nat.pow_add]; grind) rfl ?_ near) (by omega)
        apply out
        have : value β (u.drop (j + p)) / value β (d.drop p) < β ^ (i - j) := by rw [Nat.div_lt_iff_lt_mul H0]; exact small
        have b := Nat.mul_le_mul_right (β ^ j) (Nat.le_of_lt this)
        rw [← Nat.pow_add, show i - j + j = i by omega] at b
        exact b

/-- What `quotient_by` does, as the others need it. -/
def FindsAll (β : Nat) (g : List Nat → List Nat → List Nat × List Nat) : Prop :=
  ∀ u d, Shifted β d → Limbs β u → d.length ≤ u.length → Finds β u d (g u d)

/-- `quotient_by`: as long as all of the divisor counts, by all of it, and then by halves; and where `alone` says so by `far`. -/
def quotientBy (β cuts : Nat) (alone : Nat → Nat → Bool) (far f : List Nat → List Nat → List Nat × List Nat) (u d : List Nat) (v : Nat) : List Nat × List Nat :=
  let i := u.length - d.length
  let halves := byHalves β cuts (fun i => i - i / 2) f (fun u => bySchool β true u d v) d
  if alone d.length i then far u d
  else if d.length ≤ i then
    let s := f (u.drop (d.length - 1)) d
    let more := halves (d.length - 1) (d.length - 1) (u.take (d.length - 1) ++ s.1)
    (more.1, more.2 ++ s.2)
  else halves i i u

/-- **`quotient_by` finds a quotient,** whatever the lengths are at which another way begins, if `f` divides and `far` finds one where it's taken. -/
theorem quotientBy_right {β cuts : Nat} (hc : 2 ≤ cuts) {alone : Nat → Nat → Bool} {far f : List Nat → List Nat → List Nat × List Nat}
    (hf : Right β f) {u d : List Nat} (hd : Shifted β d) (hu : Limbs β u) (h : d.length ≤ u.length)
    (hfar : alone d.length (u.length - d.length) = true → Finds β u d (far u d)) :
    Finds β u d (quotientBy β cuts alone far f u d (inverse β d)) := by
  have hβ : 0 < β := by have := hd.top.2; omega
  have two2 := hd.long
  have halves (i : Nat) {u : List Nat} (hu : Limbs β u) (h : u.length = d.length + i) :
      Finds β u d (byHalves β cuts (fun i => i - i / 2) f (fun u => bySchool β true u d (inverse β d)) d i i u) := by
    refine byHalves_right hd (by omega) (ok := fun _ => True) (fun i _ hi => ⟨by omega, trivial⟩) ?_ (fun i u _ _ hu h => bySchool_cut hd hu (by omega)) i i
      (Nat.le_refl _) trivial hu h
    intro i u _ hi hu h lt
    have e : u.length - (d.drop (d.length - (i + 1))).length = i - (i - i / 2) := by rw [List.length_drop]; omega
    exact hf u _ (hd.drop (by omega)).1 hu (by rw [List.length_drop]; omega) (by rw [e]; exact lt)
  simp only [quotientBy]
  split
  · exact hfar (by assumption)
  intro P0 α δ0 hα hδ0 hP lt
  obtain ⟨i, hi⟩ : ∃ i, u.length - d.length = i := ⟨_, rfl⟩
  simp only [hi] at lt ⊢
  split
  · rename_i long
    have p1 : P0 = 1 := by omega
    subst p1
    have hα : α = 0 := by omega
    have hδ0 : δ0 = 0 := by omega
    subst hα; subst hδ0
    simp only [Nat.zero_add, Nat.one_mul] at *
    obtain ⟨j, hj⟩ : ∃ j, d.length - 1 = j := ⟨_, rfl⟩
    rw [hj]
    have cut := value_take_drop (β := β) u j
    have lt' : (u.take j).length = j := by simp; omega
    have vt := value_lt (hu.take j)
    rw [lt'] at cut vt
    have lw : (u.drop j).length - d.length = i - j := by simp; omega
    have small : value β (u.drop j) < β ^ (i - j) * value β d := by
      apply Nat.lt_of_mul_lt_mul_left (a := β ^ j)
      rw [← Nat.mul_assoc, ← Nat.pow_add, show j + (i - j) = i by omega]; omega
    obtain ⟨q, r, l1, l2, m1, m2⟩ := hf (u.drop j) d hd (hu.drop _) (by simp; omega) (by rw [lw]; exact small)
    generalize f (u.drop j) d = s at *
    have D0 : 0 < value β d := by have := hd.large.1; have := Nat.pow_pos (n := d.length - 1) hβ; omega
    have nD := Nat.mod_lt (value β (u.drop j)) D0
    have e := Nat.div_add_mod' (value β (u.drop j)) (value β d)
    have new : value β (u.take j ++ s.1) = value β (u.take j) + β ^ j * (value β (u.drop j) % value β d) := by rw [value_append, lt', r]
    have ln : (u.take j ++ s.1).length = d.length + j := by simp only [List.length_append, lt', l1]; omega
    have near := halves j (u := u.take j ++ s.1) (Limbs.append.2 ⟨hu.take j, m1⟩) ln 1 0 0 (by omega) (by omega) (.inl rfl) (by
        have := Nat.mul_le_mul_left (β ^ j) nD
        rw [Nat.mul_succ] at this
        rw [ln, Nat.add_sub_cancel_left]
        simp only [Nat.zero_add, Nat.one_mul]
        rw [new]; omega)
    rw [ln, Nat.add_sub_cancel_left] at near
    simp only [Nat.zero_add, Nat.one_mul, hj] at near
    obtain ⟨near, c1, c2, c4⟩ := near
    generalize byHalves β cuts (fun i => i - i / 2) f (fun u => bySchool β true u d (inverse β d)) d j j (u.take j ++ s.1) = more at *
    refine ⟨?_, c1, by simp only [List.length_append, c2, l2, lw]; omega, Limbs.append.2 ⟨c4, m2⟩⟩
    rw [value_append, c2, q]
    refine Near.more (Near.compose (δ := 0) (P := 1) (D' := value β d) (by omega) e.symm (Ulow := value β (u.take j)) (by rw [cut]; simp) (by rw [new]; simp) (by simp) near) (by omega)
  · have r := halves i hu (by omega) P0 α δ0 hα hδ0 hP (by rw [hi]; exact lt)
    rw [hi] at r
    exact r

end BigNumbers

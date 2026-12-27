import BigNumbers.Whole
import BigNumbers.Quotients

/-!
# Very long divisions, by an inverse

`put_right`: from a quotient that may be off by a few units the right one and the remainder, where a product modulo `β^m − 1` is enough (`putRight_right`). Newton's
iteration for the inverse of a divisor (`invert_right`; R. Brent and P. Zimmermann, "Modern Computer Arithmetic", 3.4.1), and as many limbs of a quotient at once
as the inverse has, by two products (`block_right`; "Block-Wise Barrett Division" in GMP's manual).

`divisions_right` puts everything together: every quotient and every remainder that the code finds, of any two numbers, is Lean's, with the products that the
code computes (`Whole.lean`, `everyProduct_right`), those modulo `β^m − 1` (`Schonhage.lean`, `wrappedF_wraps`), and the inverses that it finds; whatever the
lengths are at which each way is taken. Nothing is taken as given but the room, which is tested.

| here | in the code | as read |
|---|---|---|
| `raise`, `lower`, `putRight` | `engines/slean-base/src/mag/div.rs` `put_right` | `c3c423ac` |
| `allBut`, `invert` | `engines/slean-base/src/mag/div.rs` `invert` | `6122323b` |
| `block` | `engines/slean-base/src/mag/div.rs` `by_block` | `e8f7acd3` |
| `part`, `byInverse`, `quotientByInverse` | `engines/slean-base/src/mag/div.rs` `by_inverse` | `df9119ea` |
| `takesInverse` | `engines/slean-base/src/mag/div.rs` `takes_inverse` | `87df1320` |
-/

namespace BigNumbers

/-! ## Modulo `β^m − 1` -/

/-- What's taken from the products modulo `β^m − 1`: that they are right. -/
def Wraps (β : Nat) (wrapped : List Nat → List Nat → Nat → List Nat) : Prop :=
  ∀ a b m, Limbs β a → Limbs β b → a.length ≤ m → b.length ≤ m → 1 < m →
    (∃ c : Int, (value β (wrapped a b m) : Int) = value β a * value β b + (β ^ m - 1) * c) ∧ (wrapped a b m).length = m ∧ Limbs β (wrapped a b m)

/-- `put_right`'s sum of a number modulo `β^m − 1`, `m` limbs of it after the other: `fold` (`foldChunks`). -/
theorem foldsAround_right {β m : Nat} (hβ : 1 < β) (hm : 0 < m) {u : List Nat} (hu : Limbs β u) :
    (∃ c : Int, (value β (foldChunks β m u.length (List.replicate m 0) u) : Int) = value β u + (β ^ m - 1) * c)
      ∧ (foldChunks β m u.length (List.replicate m 0) u).length = m ∧ Limbs β (foldChunks β m u.length (List.replicate m 0) u) := by
  obtain ⟨l, mm, c, v⟩ := foldChunks_right hβ hm u.length (r := List.replicate m 0) (p := u) (.zeros (by omega) m) (by simp) hu
    (Nat.le_mul_of_pos_right u.length hm)
  refine ⟨⟨c, ?_⟩, l, mm⟩
  have one : 1 ≤ β ^ m := Nat.one_le_pow _ _ (by omega)
  have e : ((β ^ m - 1 : Nat) : Int) = (β : Int) ^ m - 1 := by
    have : ((β ^ m : Nat) : Int) = (β : Int) ^ m := by push_cast; rfl
    omega
  rw [v, value_zeros, e]
  simp

/-- `put_right`'s first loop: as long as what's left, `r + β^m·above`, is below 0, one more of `d` is left and one less in the quotient. -/
def raise (β : Nat) (d : List Nat) : (fuel : Nat) → (above : Int) → (r q : List Nat) → Int × List Nat × List Nat
  | fuel + 1, above, r, q =>
    if above < 0 then
      let s := sum β r d
      raise β d fuel (above + s.2.toNat) s.1 (difference β q [1]).1
    else (above, r, q)
  | 0, above, r, q => (above, r, q)

/-- Its second one: as long as it's `d` or more, one less is left and one more in the quotient. -/
def lower (β : Nat) (d : List Nat) : (fuel : Nat) → (above : Int) → (r q : List Nat) → Int × List Nat × List Nat
  | fuel + 1, above, r, q =>
    if above > 0 ∨ cmpMag (norm r) d ≠ .lt then
      let s := difference β r d
      lower β d fuel (above - s.2.toNat) s.1 (sum β q [1]).1
    else (above, r, q)
  | 0, above, r, q => (above, r, q)

/-- What's left of `U` for the quotient `q`, as the loops have it. -/
structure Left (β U D m k : Nat) (s : Int × List Nat × List Nat) (E : Int) : Prop where
  is : (value β s.2.1 : Int) + β ^ m * s.1 = E
  quotient : E = U - value β s.2.2 * D
  length : s.2.1.length = m
  lengthQ : s.2.2.length = k
  limbs : Limbs β s.2.1
  limbsQ : Limbs β s.2.2

theorem Left.sign {β U D m k : Nat} {s : Int × List Nat × List Nat} {E : Int} (h : Left β U D m k s E) : s.1 < 0 ↔ E < 0 := by
  have r := value_lt h.limbs
  rw [h.length] at r
  have cast : ((β ^ m : Nat) : Int) = (β : Int) ^ m := by push_cast; rfl
  have is := h.is
  rw [← cast] at is
  have pos : 0 < β ^ m := by omega
  generalize β ^ m = N at *
  constructor
  · intro neg
    have := Int.mul_le_mul_of_nonneg_left (show s.1 ≤ -1 by omega) (show (0 : Int) ≤ N by omega)
    omega
  · intro neg
    apply Decidable.byContradiction; intro h
    have := Int.mul_nonneg (show (0 : Int) ≤ N by omega) (show 0 ≤ s.1 by omega)
    omega

theorem raise_right {β U D m k : Nat} (hβ : 1 < β) {d : List Nat} (hd : Limbs β d) (vd : value β d = D) (ld : d.length ≤ m) (k0 : 0 < k) (fuel j : Nat)
    (hj : j ≤ fuel) {above : Int} {r q : List Nat} {E : Int} (h : Left β U D m k (above, r, q) E) (low : -(j * D : Int) ≤ E) :
    ∃ E', Left β U D m k (raise β d fuel above r q) E' ∧ 0 ≤ E' ∧ (E' < D ∨ E' = E) := by
  induction fuel generalizing j above r q E with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact ⟨E, h, by simpa using low, .inr rfl⟩
  | succ fuel ih =>
    simp only [raise]
    have sign := h.sign
    simp only at sign
    split
    · rename_i neg
      have E0 := sign.1 neg
      obtain ⟨is, quot, lr, lq, mr, mq⟩ := h
      simp only at is quot lr lq mr mq
      -- there is one of the divisor to give back
      have q1 : 1 ≤ value β q := by
        apply Nat.pos_of_ne_zero; intro z
        rw [z] at quot; omega
      have one : Limbs β [1] := Limbs.cons.2 ⟨hβ, .nil⟩
      have v1 : value β [1] = 1 := by simp [value]
      have l1 : [1].length ≤ q.length := by simp; omega
      obtain ⟨dv, dl, dm⟩ := difference_right hβ l1 mq one
      have nb := difference_borrow hβ l1 mq one
      rw [v1] at dv nb
      have none : (difference β q [1]).2 = false := by
        cases c : (difference β q [1]).2
        · rfl
        · have := nb.1 c; omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at dv
      obtain ⟨sv, sl, sm⟩ := sum_right hβ (show d.length ≤ r.length by omega) mr hd
      generalize sum β r d = s at *
      rw [lr, vd] at sv
      have sv : (value β s.1 + β ^ m * s.2.toNat : Int) = value β r + D := by exact_mod_cast sv
      have j1 : 1 ≤ j := by
        apply Nat.pos_of_ne_zero; intro z
        subst z; simp at low; omega
      have next : Left β U D m k (above + s.2.toNat, s.1, (difference β q [1]).1) (E + D) := by
        refine ⟨?_, ?_, sl.trans lr, dl.trans lq, sm, dm⟩
        · simp only; rw [Int.mul_add]; omega
        · simp only
          have dv : (value β (difference β q [1]).1 : Int) = value β q - 1 := by omega
          rw [quot, dv]; grind
      obtain ⟨E', h', p', b'⟩ := ih (j - 1) (by omega) next (by
        have : ((j - 1 : Nat) : Int) = j - 1 := by omega
        rw [this, Int.sub_mul]; omega)
      exact ⟨E', h', p', .inl (by omega)⟩
    · rename_i pos
      exact ⟨E, h, by omega, .inr rfl⟩

theorem lower_right {β U D m k : Nat} (hβ : 1 < β) {d : List Nat} (hd : Limbs β d) (nd : Normal d) (vd : value β d = D) (ld : d.length ≤ m) (k0 : 0 < k)
    (lt : U < β ^ k * D) (fuel j : Nat) (hj : j ≤ fuel) {above : Int} {r q : List Nat} {E : Int} (h : Left β U D m k (above, r, q) E) (E0 : 0 ≤ E)
    (high : E < (j + 1) * D) :
    ∃ E', Left β U D m k (lower β d fuel above r q) E' ∧ 0 ≤ E' ∧ E' < D := by
  induction fuel generalizing j above r q E with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact ⟨E, h, E0, by simpa using high⟩
  | succ fuel ih =>
    simp only [lower]
    have sign := h.sign
    simp only at sign
    obtain ⟨is, quot, lr, lq, mr, mq⟩ := h
    simp only at is quot lr lq mr mq
    have order := cmpMag_right (by omega) mr.norm hd (norm_normal r) nd
    rw [value_norm, vd] at order
    have vr := value_lt mr
    have vdl := value_lt hd
    rw [lr] at vr
    rw [vd] at vdl
    have pow : β ^ d.length ≤ β ^ m := Nat.pow_le_pow_right (by omega) ld
    have cast : ((β ^ m : Nat) : Int) = (β : Int) ^ m := by push_cast; rfl
    have more : (above > 0 ∨ cmpMag (norm r) d ≠ .lt) ↔ (D : Int) ≤ E := by
      rw [order, ne_eq, Nat.compare_eq_lt, Nat.not_lt]
      rw [← cast] at is
      generalize β ^ m = N at *
      by_cases a0 : above = 0
      · subst a0
        simp only [Int.mul_zero, Int.add_zero] at is
        constructor
        · rintro (g | g) <;> omega
        · intro g; right; omega
      · have : 1 ≤ above := by omega
        have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ N by omega)
        exact ⟨fun _ => by omega, fun _ => .inl (by omega)⟩
    split
    · rename_i g
      have g := more.1 g
      -- there's room for one more
      have room : value β q + 1 < β ^ k := by
        have g : (value β q + 1) * D ≤ U := by
          have : ((value β q + 1) * D : Int) ≤ U := by rw [Int.add_mul, Int.one_mul]; omega
          exact_mod_cast this
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt g lt)
      have one : Limbs β [1] := Limbs.cons.2 ⟨hβ, .nil⟩
      have v1 : value β [1] = 1 := by simp [value]
      obtain ⟨av, al, am⟩ := sum_right hβ (show [1].length ≤ q.length by simp; omega) mq one
      rw [v1, lq] at av
      have none : (sum β q [1]).2 = false := by
        cases c : (sum β q [1]).2
        · rfl
        · rw [c, Bool.toNat_true, Nat.mul_one] at av; omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at av
      obtain ⟨sv, sl, sm⟩ := difference_right hβ (show d.length ≤ r.length by omega) mr hd
      generalize difference β r d = s at *
      rw [lr, vd] at sv
      have sv : (value β s.1 + D : Int) = value β r + β ^ m * s.2.toNat := by exact_mod_cast sv
      have j1 : 1 ≤ j := by
        apply Nat.pos_of_ne_zero; intro z
        subst z; simp at high; omega
      have next : Left β U D m k (above - s.2.toNat, s.1, (sum β q [1]).1) (E - D) := by
        refine ⟨?_, ?_, sl.trans lr, al.trans lq, sm, am⟩
        · simp only; rw [Int.mul_sub]; omega
        · simp only
          have av : (value β (sum β q [1]).1 : Int) = value β q + 1 := by omega
          rw [quot, av]; grind
      exact ih (j - 1) (by omega) next (by omega) (by
        have : ((j - 1 : Nat) : Int) = j - 1 := by omega
        rw [this]
        have : ((j : Int) - 1 + 1) * D = (j + 1) * D - D := by grind
        omega)
    · rename_i g
      exact ⟨E, ⟨is, quot, lr, lq, mr, mq⟩, E0, Int.lt_of_not_ge fun h => g (more.2 h)⟩

/-- `put_right`: the quotient of `u` by `d`, from a `q` that may be off by a few units, and the remainder. `wrap` gives the length of the product. -/
def putRight (β : Nat) (wrapped : List Nat → List Nat → Nat → List Nat) (wrap : Nat → Nat) (fuel : Nat) (q u d : List Nat) : List Nat × List Nat :=
  let m := wrap d.length
  let r := foldChunks β m u.length (List.replicate m 0) u
  let s := difference β r (wrapped q d m)
  let r := if s.2 then (difference β s.1 [1]).1 else s.1
  let lowest := (u.headD 0 + β - q.headD 0 * d.headD 0 % β) % β
  let t := (r.headD 0 + β - lowest) % β
  let times : Int := if 2 * t < β then t else t - β
  let s := if times < 0 then sum β r [times.natAbs] else difference β r [times.natAbs]
  let above : Int := if times < 0 then times + s.2.toNat else times - s.2.toNat
  let a := raise β d fuel above s.1 q
  let b := lower β d fuel a.1 a.2.1 a.2.2
  (b.2.2, b.2.1.take d.length)

theorem headD_mod {β : Nat} {xs : List Nat} (h : Limbs β xs) (h0 : xs ≠ []) : ∃ c, value β xs = xs.headD 0 + β * c := by
  cases xs with
  | nil => exact absurd rfl h0
  | cons x xs => exact ⟨_, rfl⟩

/-- **`put_right` divides,** if the quotient is off by eight units at most. -/
theorem putRight_right {β : Nat} (hβ : 20 ≤ β) {wrapped : List Nat → List Nat → Nat → List Nat} (hw : Wraps β wrapped) {wrap : Nat → Nat}
    (hm : ∀ n, n ≤ wrap n) {fuel : Nat} (hf : 8 ≤ fuel) {q u d : List Nat} (hq : Limbs β q) (hu : Limbs β u) (hd : Limbs β d) (nd : Normal d)
    (d2 : 2 ≤ d.length) (q0 : q ≠ []) (u0 : u ≠ []) (lq : q.length ≤ d.length) (lt : value β u < β ^ q.length * value β d)
    (low : -(8 * value β d : Int) ≤ value β u - value β q * value β d) (high : (value β u : Int) - value β q * value β d ≤ 8 * value β d) :
    let r := putRight β wrapped wrap fuel q u d
    value β r.1 = value β u / value β d ∧ value β r.2 = value β u % value β d ∧ r.1.length = q.length ∧ r.2.length = d.length ∧ Limbs β r.1
      ∧ Limbs β r.2 := by
  have hβ1 : 1 < β := by omega
  have m2 := hm d.length
  simp only [putRight]
  generalize wrap d.length = m at *
  -- both sides modulo `β^m − 1`
  obtain ⟨⟨c1, v1⟩, l1, m1⟩ := foldsAround_right hβ1 (show 0 < m by omega) hu
  obtain ⟨⟨c2, v2⟩, l2, m2'⟩ := hw q d m hq hd (by omega) m2 (by omega)
  generalize foldChunks β m u.length (List.replicate m 0) u = r1 at *
  generalize wrapped q d m = p at *
  have cast : ((β ^ m : Nat) : Int) = (β : Int) ^ m := by push_cast; rfl
  rw [← cast] at v1 v2
  have vr1 := value_lt m1
  have vp := value_lt m2'
  rw [l1] at vr1
  rw [l2] at vp
  have N1 : 1 < β ^ m := Nat.one_lt_pow (by omega) hβ1
  -- the difference, modulo it
  obtain ⟨r2, e2, ⟨c3, v3⟩, l3, m3⟩ : ∃ r2, (if (difference β r1 p).2 then (difference β (difference β r1 p).1 [1]).1 else (difference β r1 p).1) = r2
      ∧ (∃ c : Int, (value β r2 : Int) = value β u - value β q * value β d + ((β ^ m : Nat) - 1) * c) ∧ r2.length = m ∧ Limbs β r2 := by
    obtain ⟨dv, dl, dm⟩ := difference_right hβ1 (show p.length ≤ r1.length by omega) m1 m2'
    have nb := difference_borrow hβ1 (show p.length ≤ r1.length by omega) m1 m2'
    generalize difference β r1 p = s at *
    rw [l1] at dv
    refine ⟨_, rfl, ?_⟩
    cases c : s.2
    · rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at dv
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨⟨c1 - c2, ?_⟩, dl.trans l1, dm⟩
      have : (value β s.1 : Int) = value β r1 - value β p := by omega
      rw [this, v1, v2]; grind
    · rw [c, Bool.toNat_true, Nat.mul_one] at dv
      have less := nb.1 c
      have one : Limbs β [1] := Limbs.cons.2 ⟨hβ1, .nil⟩
      have w1 : value β [1] = 1 := by simp [value]
      have lo : [1].length ≤ s.1.length := by simp; omega
      obtain ⟨ev, el, em⟩ := difference_right hβ1 lo dm one
      have nb' := difference_borrow hβ1 lo dm one
      rw [w1] at ev nb'
      have none : (difference β s.1 [1]).2 = false := by
        cases c' : (difference β s.1 [1]).2
        · rfl
        · have := nb'.1 c'; omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at ev
      simp only [ite_true]
      refine ⟨⟨c1 - c2 + 1, ?_⟩, el.trans (dl.trans l1), em⟩
      have : (value β (difference β s.1 [1]).1 : Int) = value β r1 - value β p + (β ^ m : Nat) - 1 := by omega
      rw [this, v1, v2]; grind
  rw [e2]
  have vr2 := value_lt m3
  rw [l3] at vr2
  -- so many times `β^m − 1` they are apart
  obtain ⟨j, hj⟩ : ∃ j, -c3 = j := ⟨_, rfl⟩
  have E : (value β u : Int) - value β q * value β d = value β r2 + ((β ^ m : Nat) - 1) * j := by rw [v3, ← hj]; grind
  have vd := value_lt hd
  have pow : β ^ d.length ≤ β ^ m := Nat.pow_le_pow_right (by omega) m2
  have j1 : j < 9 := by
    apply Int.lt_of_mul_lt_mul_left (a := ((β ^ m : Nat) - 1 : Int)) _ (by omega); omega
  have j2 : -10 < j := by
    apply Int.lt_of_mul_lt_mul_left (a := ((β ^ m : Nat) - 1 : Int)) _ (by omega); omega
  -- which the lowest limbs say
  obtain ⟨a, ha⟩ := headD_mod hu u0
  obtain ⟨b, hb⟩ := headD_mod hq q0
  obtain ⟨c, hc⟩ := headD_mod hd (List.length_pos_iff.1 (by omega))
  obtain ⟨e, he⟩ := headD_mod m3 (List.length_pos_iff.1 (by omega))
  have lu : u.headD 0 < β := by cases u with | nil => exact absurd rfl u0 | cons x u => exact (Limbs.cons.1 hu).1
  have lr : r2.headD 0 < β := by cases r2 with | nil => simp at l3; omega | cons x u => exact (Limbs.cons.1 m3).1
  have times : (if 2 * ((r2.headD 0 + β - (u.headD 0 + β - q.headD 0 * d.headD 0 % β) % β) % β) < β
      then (((r2.headD 0 + β - (u.headD 0 + β - q.headD 0 * d.headD 0 % β) % β) % β : Nat) : Int)
      else ((r2.headD 0 + β - (u.headD 0 + β - q.headD 0 * d.headD 0 % β) % β) % β : Nat) - β) = j := by
    have t1 := Nat.div_add_mod (q.headD 0 * d.headD 0) β
    have t2 := Nat.mod_lt (q.headD 0 * d.headD 0) (show 0 < β by omega)
    obtain ⟨k1, s1⟩ := sub_mod (n := β) (a := u.headD 0) (b := q.headD 0 * d.headD 0 % β) (by omega)
    have t3 := Nat.mod_lt (u.headD 0 + β - q.headD 0 * d.headD 0 % β) (show 0 < β by omega)
    generalize (u.headD 0 + β - q.headD 0 * d.headD 0 % β) % β = lowest at *
    obtain ⟨k2, s2⟩ := sub_mod (n := β) (a := r2.headD 0) (b := lowest) (by omega)
    have t4 := Nat.mod_lt (r2.headD 0 + β - lowest) (show 0 < β by omega)
    generalize (r2.headD 0 + β - lowest) % β = t at *
    have parts : (t : Int) - j = β * (k2 - k1 - (q.headD 0 * d.headD 0 / β : Nat) + a - q.headD 0 * c - b * d.headD 0 - β * b * c - e
        - (β ^ (m - 1) : Nat) * j) := by
      have ha : (value β u : Int) = u.headD 0 + β * a := by exact_mod_cast ha
      have hb : (value β q : Int) = q.headD 0 + β * b := by exact_mod_cast hb
      have hc : (value β d : Int) = d.headD 0 + β * c := by exact_mod_cast hc
      have he : (value β r2 : Int) = r2.headD 0 + β * e := by exact_mod_cast he
      have t1 : (β * (q.headD 0 * d.headD 0 / β : Nat) + (q.headD 0 * d.headD 0 % β : Nat) : Int) = q.headD 0 * d.headD 0 := by exact_mod_cast t1
      have pm : ((β ^ m : Nat) : Int) = β * (β ^ (m - 1) : Nat) := by
        have : β ^ m = β * β ^ (m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        exact_mod_cast this
      rw [ha, hb, hc, he, pm] at E
      rw [s2, s1]
      generalize (β ^ (m - 1) : Nat) = M at *
      generalize (q.headD 0 * d.headD 0 / β : Nat) = Q at *
      generalize (q.headD 0 * d.headD 0 % β : Nat) = R at *
      generalize (u.headD 0 : Int) = u1 at *
      generalize (r2.headD 0 : Int) = r3 at *
      generalize (q.headD 0 : Int) = q1 at *
      generalize (d.headD 0 : Int) = d1 at *
      have : (R : Int) = q1 * d1 - β * Q := by omega
      rw [this]
      grind
    generalize (k2 - k1 - (q.headD 0 * d.headD 0 / β : Nat) + a - q.headD 0 * c - b * d.headD 0 - β * b * c - e - (β ^ (m - 1) : Nat) * j : Int) = z at *
    have z1 : z < 2 := by
      apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega); omega
    have z2 : -1 < z := by
      apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega); omega
    have : z = 0 ∨ z = 1 := by omega
    split
    · rcases this with rfl | rfl <;> omega
    · rcases this with rfl | rfl <;> omega
  rw [times]
  obtain ⟨by', eby⟩ : ∃ x, j.natAbs = x := ⟨_, rfl⟩
  rw [eby]
  have lby : Limbs β [by'] := Limbs.cons.2 ⟨by omega, .nil⟩
  have vby : value β [by'] = by' := by simp [value]
  have oby : [by'].length ≤ r2.length := by simp; omega
  -- and what's left has its limbs then
  have start : Left β (value β u) (value β d) m q.length
      (if j < 0 then j + (if j < 0 then sum β r2 [by'] else difference β r2 [by']).2.toNat else j - (if j < 0 then sum β r2 [by'] else difference β r2 [by']).2.toNat,
        (if j < 0 then sum β r2 [by'] else difference β r2 [by']).1, q) (value β u - value β q * value β d) := by
    by_cases neg : j < 0
    · simp only [neg, ite_true]
      obtain ⟨sv, sl, sm⟩ := sum_right hβ1 oby m3 lby
      rw [vby, l3] at sv
      refine ⟨?_, rfl, sl.trans l3, rfl, sm, hq⟩
      simp only
      have sv : (value β (sum β r2 [by']).1 + (β ^ m : Nat) * (sum β r2 [by']).2.toNat : Int) = value β r2 - j := by
        have : (by' : Int) = -j := by omega
        have sv : (value β (sum β r2 [by']).1 + (β ^ m : Nat) * (sum β r2 [by']).2.toNat : Int) = value β r2 + by' := by exact_mod_cast sv
        omega
      rw [← cast, E, Int.mul_add, Int.sub_mul]; omega
    · simp only [neg, ite_false]
      obtain ⟨sv, sl, sm⟩ := difference_right hβ1 oby m3 lby
      rw [vby, l3] at sv
      refine ⟨?_, rfl, sl.trans l3, rfl, sm, hq⟩
      simp only
      have sv : (value β (difference β r2 [by']).1 + j : Int) = value β r2 + (β ^ m : Nat) * (difference β r2 [by']).2.toNat := by
        have : (by' : Int) = j := by omega
        rw [← this]; exact_mod_cast sv
      rw [← cast, E, Int.mul_sub, Int.sub_mul]; omega
  have k0 : 0 < q.length := List.length_pos_iff.2 q0
  have D0 : 0 < value β d := by
    apply Nat.pos_of_ne_zero; intro z
    rw [z, Nat.mul_zero] at lt; omega
  obtain ⟨E1, h1, p1, b1⟩ := raise_right hβ1 hd rfl m2 k0 fuel 8 hf start (by simpa using low)
  obtain ⟨E2, h2, p2, b2⟩ := lower_right hβ1 hd nd rfl m2 k0 lt fuel 8 hf (above := (raise β d fuel _ _ q).1) (r := (raise β d fuel _ _ q).2.1)
    (q := (raise β d fuel _ _ q).2.2) h1 p1 (by rcases b1 with b1 | b1 <;> omega)
  generalize lower β d fuel _ _ _ = x at *
  have sign := h2.sign
  obtain ⟨is, quot, lr', lq', mr', mq'⟩ := h2
  have vr' := value_lt mr'
  rw [lr'] at vr'
  rw [← cast] at is
  have above0 : x.1 = 0 := by
    apply Decidable.byContradiction; intro z
    have : 1 ≤ x.1 := by omega
    have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ (β ^ m : Nat) by omega)
    omega
  rw [above0, Int.mul_zero, Int.add_zero] at is
  have total : value β u = value β x.2.2 * value β d + value β x.2.1 := by
    have : (value β u : Int) = value β x.2.2 * value β d + value β x.2.1 := by omega
    exact_mod_cast this
  have small : value β x.2.1 < value β d := by omega
  obtain ⟨o, o'⟩ := only total small
  have cut := value_take_drop (β := β) x.2.1 d.length
  have lt' : (x.2.1.take d.length).length = d.length := by simp; omega
  rw [lt'] at cut
  have none : value β (x.2.1.drop d.length) = 0 := by
    apply Nat.eq_zero_of_not_pos; intro p
    have := Nat.le_mul_of_pos_right (β ^ d.length) p
    omega
  rw [none, Nat.mul_zero, Nat.add_zero] at cut
  exact ⟨o.symm, by rw [← cut]; exact o'.symm, lq', lt', mq', mr'.take _⟩

/-! ## The inverse of a divisor -/

/-- `β^(n+h) − 1 − d·β^h`, for the `n` limbs of `d`. -/
def allBut (β h : Nat) (d : List Nat) : List Nat := List.replicate h (β - 1) ++ d.map (β - 1 - ·)

theorem allBut_right {β : Nat} (hβ : 0 < β) (h : Nat) {d : List Nat} (hd : Limbs β d) :
    value β (allBut β h d) + 1 + value β d * β ^ h = β ^ (d.length + h) ∧ (allBut β h d).length = h + d.length ∧ Limbs β (allBut β h d) := by
  have m : value β (d.map (β - 1 - ·)) + value β d + 1 = β ^ d.length ∧ Limbs β (d.map (β - 1 - ·)) := by
    induction d with
    | nil => simp [value, Limbs.nil]
    | cons x d ih =>
      obtain ⟨hx, hd⟩ := Limbs.cons.1 hd
      obtain ⟨v, l⟩ := ih hd
      refine ⟨?_, Limbs.cons.2 ⟨show β - 1 - x < β by omega, l⟩⟩
      simp only [List.map_cons, value, List.length_cons, Nat.pow_succ']
      rw [← v]
      generalize value β (d.map (β - 1 - ·)) = a at *
      obtain ⟨y, hy⟩ : ∃ y, β - 1 - x = y := ⟨_, rfl⟩
      rw [hy]
      have : β = x + y + 1 := by omega
      rw [Nat.mul_add, Nat.mul_add]; omega
  obtain ⟨m, l⟩ := m
  have one := value_max hβ h
  refine ⟨?_, by simp [allBut], Limbs.append.2 ⟨.max hβ h, l⟩⟩
  rw [allBut, value_append, List.length_replicate, Nat.pow_add, ← m]
  generalize value β (d.map (β - 1 - ·)) = a at *
  generalize value β (List.replicate h (β - 1)) = b at *
  rw [← one]; grind

/-- `x` is the inverse of `d`: `(β^n + x)·d` is below `β^(2n)`, and `(β^n + x + 2)·d` above it. -/
structure Inverts (β : Nat) (d x : List Nat) : Prop where
  length : x.length = d.length
  limbs : Limbs β x
  below : value β d * (β ^ d.length + value β x) < β ^ d.length * β ^ d.length
  above : β ^ d.length * β ^ d.length < value β d * (β ^ d.length + value β x + 2)

/-- `invert`: for fewer limbs than `newton` by a division `f`, and else from the inverse of the higher half of the limbs, which `right` (that's `put_right`) makes
right for all of them, by a step of Newton's iteration for the lower half. -/
def invert (β newton : Nat) (f : List Nat → List Nat → List Nat × List Nat) (right : List Nat → List Nat → List Nat → List Nat × List Nat)
    (mul : List Nat → List Nat → List Nat) : (fuel : Nat) → List Nat → List Nat
  | 0, d => (f (allBut β d.length d) d).2
  | fuel + 1, d =>
    if d.length < newton then (f (allBut β d.length d) d).2 else
    let l := (d.length - 1) / 2
    let h := d.length - l
    let s := right (invert β newton f right mul fuel (d.drop l)) (allBut β h d) d
    let rest := s.2.drop l
    let t := mul rest s.1
    let t := t.take h ++ (sum β (t.drop h) rest).1
    t.drop (2 * h - l) ++ s.1

/-- **One step of Newton's iteration.** `B = β^h`, `L = β^l` with `l < h`; `X1` is the quotient of `B·N - 1` by the divisor `D` of `n = h + l` limbs, and `r` what
that leaves; `T` is `r` without its `l` lowest limbs, and `F` the highest `l` limbs of `T·X1`, whose `2·h` limbs are `P·L = B²`. -/
theorem newton_step {β B L N D X1 r T F P : Nat} (hβ : 3 ≤ β) (hN : N = B * L) (hL : L * β ≤ B) (hD : D < N) (large : N ≤ 2 * D) (e : D * X1 + r + 1 = B * N)
    (hr : r < D) (t1 : T * L ≤ r) (t2 : r < (T + 1) * L) (hP : P * L = B * B) (f1 : F * P ≤ T * X1) (f2 : T * X1 < (F + 1) * P) :
    T * X1 < B * B ∧ D * (L * X1 + F) < N * N ∧ N * N < D * (L * X1 + F + 2) := by
  have hB : 0 < B := by
    apply Nat.pos_of_ne_zero; intro z; subst z; rw [Nat.zero_mul] at hN; omega
  have hL0 : 0 < L := by
    apply Nat.pos_of_ne_zero; intro z; subst z; rw [Nat.mul_zero] at hN; omega
  have BB : 0 < B * B := Nat.mul_pos hB hB
  -- `T·X1·L ≤ r·X1`, which is less than `D·X1`
  have a1 : T * X1 * L ≤ r * X1 := by
    have : T * X1 * L = T * L * X1 := by grind
    rw [this]; exact Nat.mul_le_mul_right _ t1
  have a2 : D * X1 < B * B * L := by
    have : B * B * L = B * N := by rw [hN]; grind
    omega
  have c1 : T * X1 < B * B := by
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    have : r * X1 ≤ D * X1 := Nat.mul_le_mul_right _ (Nat.le_of_lt hr)
    omega
  have sq : N * N = B * N * L := by conv => lhs; rw [hN]
                                    rw [hN]; grind
  have split : D * (L * X1 + F) + (r + 1) * L = N * N + D * F := by
    have : (D * X1 + r + 1) * L = N * N := by rw [e, sq]
    have : (D * X1 + r + 1) * L = D * (L * X1) + (r + 1) * L := by grind
    rw [Nat.mul_add]; omega
  refine ⟨c1, ?_, ?_⟩
  · -- `D·F ≤ L·r`
    have : D * F ≤ L * r := by
      apply Nat.le_of_mul_le_mul_right (c := B * B) _ BB
      have b1 : D * F * (B * B) = D * (F * P) * L := by rw [← hP]; grind
      have b2 : D * (F * P) * L ≤ D * (T * X1) * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f1)
      have b3 : D * (T * X1) * L ≤ D * X1 * r := by
        have : D * (T * X1) * L = D * X1 * (T * L) := by grind
        rw [this]; exact Nat.mul_le_mul_left _ t1
      have b4 : D * X1 * r ≤ B * N * r := Nat.mul_le_mul_right _ (by omega)
      have b5 : B * N * r = L * r * (B * B) := by rw [hN]; grind
      omega
    have : (r + 1) * L = L * r + L := by grind
    omega
  · -- `(r + 1)·L < D·F + 2·D`
    have : (r + 1) * L < D * F + 2 * D := by
      apply Nat.lt_of_mul_lt_mul_right (a := B * B)
      -- in integers: `D·(F + 1)·B² > D·X1·(r + 1 - L)`
      have b1 : (D * (F + 1) * (B * B) : Int) ≥ (D * X1) * ((r + 1) - L) := by
        have g1 : (T * X1 : Int) + 1 ≤ (F + 1) * P := by exact_mod_cast f2
        have g2 : (r + 1 : Int) ≤ (T + 1) * L := by exact_mod_cast t2
        have g3 : (D * (F + 1) * (B * B) : Int) = D * L * ((F + 1) * P) := by
          have : (P * L : Int) = B * B := by exact_mod_cast hP
          rw [← this]; grind
        have g4 : (D * L * (T * X1) : Int) ≤ D * L * ((F + 1) * P) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by exact_mod_cast Nat.zero_le _)
        have g5 : (D * X1 * ((r + 1) - L) : Int) ≤ D * X1 * (T * L) :=
          Int.mul_le_mul_of_nonneg_left (by rw [Int.add_mul, Int.one_mul] at g2; omega) (by exact_mod_cast Nat.zero_le _)
        have g6 : (D * L * (T * X1) : Int) = D * X1 * (T * L) := by grind
        rw [g3]; omega
      have ei : (D * X1 : Int) = B * N - (r + 1) := by
        have : (D * X1 + r + 1 : Int) = B * N := by exact_mod_cast e
        omega
      rw [ei] at b1
      -- what's lost is less than `D·B²`
      have b2 : ((r + 1) * (r + 1) : Int) ≤ D * N := by
        have : (r + 1) * (r + 1) ≤ D * N := Nat.mul_le_mul hr (by omega)
        exact_mod_cast this
      have b3 : 3 * (L * B * D) ≤ D * (B * B) := by
        have : 3 * L ≤ B := by
          have := Nat.mul_le_mul_left L hβ
          omega
        have := Nat.mul_le_mul_right (B * D) this
        have g : 3 * L * (B * D) = 3 * (L * B * D) := by grind
        have g' : B * (B * D) = D * (B * B) := by grind
        omega
      have b4 : B * N * L ≤ 2 * (L * B * D) := by
        have := Nat.mul_le_mul_left (B * L) large
        have g : B * L * N = B * N * L := by grind
        have g' : B * L * (2 * D) = 2 * (L * B * D) := by grind
        omega
      have b3 : (3 * (L * B * D) : Int) ≤ D * (B * B) := by exact_mod_cast b3
      have b4 : (B * N * L : Int) ≤ 2 * (L * B * D) := by exact_mod_cast b4
      have b5 : (D * N : Int) = L * B * D := by rw [hN]; push_cast; grind
      have b6 : (B * N : Int) * (r + 1) = L * (r + 1) * (B * B) := by rw [hN]; push_cast; grind
      have r0 : (0 : Int) < (r + 1) * L := by exact_mod_cast Nat.mul_pos (Nat.succ_pos r) hL0
      have goal : ((r + 1) * L * (B * B) : Int) < (D * F + 2 * D) * (B * B) := by
        have g1 : ((D * F + 2 * D) * (B * B) : Int) = D * (F + 1) * (B * B) + D * (B * B) := by grind
        have g2 : ((B * N - (r + 1)) * ((r + 1) - L) : Int) = B * N * (r + 1) - B * N * L - (r + 1) * (r + 1) + (r + 1) * L := by grind
        have g3 : (L * (r + 1) * (B * B) : Int) = (r + 1) * L * (B * B) := by grind
        rw [g1]; rw [g2] at b1; omega
      exact_mod_cast goal
    rw [Nat.mul_add D (L * X1 + F) 2]; omega

/-- `right` does what `put_right` does: puts a quotient right that's off by eight units at most, and gives the remainder. -/
def PutsRight (β : Nat) (right : List Nat → List Nat → List Nat → List Nat × List Nat) : Prop :=
  ∀ q u d, Limbs β q → Limbs β u → Shifted β d → q ≠ [] → u ≠ [] → q.length ≤ d.length → value β u < β ^ q.length * value β d →
    -(8 * value β d : Int) ≤ value β u - value β q * value β d → (value β u : Int) - value β q * value β d ≤ 8 * value β d →
    value β (right q u d).1 = value β u / value β d ∧ value β (right q u d).2 = value β u % value β d ∧ (right q u d).1.length = q.length
      ∧ (right q u d).2.length = d.length ∧ Limbs β (right q u d).1 ∧ Limbs β (right q u d).2

theorem Shifted.normal {β : Nat} {d : List Nat} (h : Shifted β d) : Normal d := by
  have t := h.top
  have two2 := h.long
  rw [Normal, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rw [List.getD, List.getElem?_eq_getElem (by omega)] at t
  intro z
  simp only [Option.some.injEq] at z
  simp only [Option.getD_some] at t
  rw [z] at t
  obtain ⟨t1, t2⟩ := t
  omega

theorem put_right_puts_right {β : Nat} (hβ : 20 ≤ β) {wrapped : List Nat → List Nat → Nat → List Nat} (hw : Wraps β wrapped) {wrap : Nat → Nat}
    (hm : ∀ n, n ≤ wrap n) {fuel : Nat} (hf : 8 ≤ fuel) : PutsRight β (putRight β wrapped wrap fuel) :=
  fun _ _ _ hq hu hd q0 u0 lq lt low high => putRight_right hβ hw hm hf hq hu hd.limbs hd.normal hd.long q0 u0 lq lt low high

/-- **`invert` gives the inverse,** whatever the length is from which on it goes by halves, and however often it does. -/
theorem invert_right {β newton : Nat} (hβ : 3 ≤ β) (hn : 3 ≤ newton) {f : List Nat → List Nat → List Nat × List Nat}
    (hf : Right β f) {right : List Nat → List Nat → List Nat → List Nat × List Nat} (hr : PutsRight β right) {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul)
    (fuel : Nat) {d : List Nat} (hd : Shifted β d) : Inverts β d (invert β newton f right mul fuel d) := by
  have base {d : List Nat} (hd : Shifted β d) : Inverts β d (f (allBut β d.length d) d).2 := by
    obtain ⟨v, l, m⟩ := allBut_right (β := β) (by omega) d.length hd.limbs
    have large := hd.large.2
    have small := value_lt hd.limbs
    have pos : 0 < value β d := by omega
    rw [Nat.pow_add] at v
    obtain ⟨q, r, l1, l2, m1, m2⟩ := hf (allBut β d.length d) d hd m (by omega) (by
      rw [l, Nat.add_sub_cancel]
      generalize β ^ d.length = N at *
      have : N * N ≤ N * (2 * value β d) := Nat.mul_le_mul_left _ large
      have g : N * (2 * value β d) = 2 * (N * value β d) := by grind
      have g' : value β d * N = N * value β d := Nat.mul_comm _ _
      omega)
    generalize f (allBut β d.length d) d = s at *
    have e := Nat.div_add_mod' (value β (allBut β d.length d)) (value β d)
    have nd := Nat.mod_lt (value β (allBut β d.length d)) pos
    rw [← q, ← r] at e
    rw [← r] at nd
    refine ⟨by omega, m2, ?_, ?_⟩
    · rw [Nat.mul_add, Nat.mul_comm (value β d) (value β s.2)]; omega
    · rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (value β d) (value β s.2)]; omega
  induction fuel generalizing d with
  | zero => exact base hd
  | succ fuel ih =>
    simp only [invert]
    split
    · exact base hd
    · rename_i long
      have two2 := hd.long
      obtain ⟨l, hl⟩ : ∃ l, (d.length - 1) / 2 = l := ⟨_, rfl⟩
      rw [hl]
      obtain ⟨h, hh⟩ : ∃ h, d.length - l = h := ⟨_, rfl⟩
      rw [hh]
      obtain ⟨hd', _⟩ := hd.drop (p := l) (by omega)
      obtain ⟨xl, xm, x1, x2⟩ := ih hd'
      generalize invert β newton f right mul fuel (d.drop l) = x at *
      have ld : (d.drop l).length = h := by simp; omega
      rw [ld] at xl x1 x2
      -- the powers of `β`, and the divisor
      obtain ⟨B, hB⟩ : ∃ B, β ^ h = B := ⟨_, rfl⟩
      obtain ⟨L, hL⟩ : ∃ L, β ^ l = L := ⟨_, rfl⟩
      have hN : β ^ d.length = B * L := by rw [← hB, ← hL, ← Nat.pow_add]; congr 1; omega
      have hLB : L * β ≤ B := by rw [← hB, ← hL, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have L0 : 0 < L := hL ▸ Nat.pow_pos (by omega)
      have B0 : 0 < B := hB ▸ Nat.pow_pos (by omega)
      have small := value_lt hd.limbs
      have large := hd.large.2
      have cut := value_take_drop (β := β) d l
      have lt' : (d.take l).length = l := by simp; omega
      have vl := value_lt (hd.limbs.take l)
      rw [lt', hL] at cut vl
      have xv := value_lt xm
      rw [xl, hB] at xv
      rw [hN] at small large
      rw [hB] at x1 x2
      obtain ⟨uv, ul, um⟩ := allBut_right (β := β) (by omega) h hd.limbs
      rw [Nat.pow_add, hN, hB] at uv
      generalize allBut β h d = u at *
      -- the inverse of the higher half is right for all of it, but for a few units
      have near : (value β u : Int) - value β x * value β d = B * (B * L) - 1 - value β d * (B + value β x) := by
        have : (value β u + 1 + value β d * B : Int) = B * L * B := by exact_mod_cast uv
        have g : (B * L * B : Int) = B * (B * L) := by grind
        rw [Int.mul_add]
        have g' : (value β x * value β d : Int) = value β d * value β x := Int.mul_comm _ _
        omega
      generalize hD : value β d = D at *
      generalize value β (d.drop l) = Dh at *
      generalize value β (d.take l) = Dl at *
      have low : -(8 * D : Int) ≤ value β u - value β x * D := by
        rw [near]
        -- `D·X = Dl·X + L·(Dh·X)`
        have a1 : D * (B + value β x) = Dl * (B + value β x) + L * (Dh * (B + value β x)) := by rw [cut]; grind
        have a2 : Dl * (B + value β x) ≤ L * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
        have a3 : L * (Dh * (B + value β x)) ≤ L * (B * B) := Nat.mul_le_mul_left _ (by omega)
        have a4 : L * (2 * B) = 2 * (B * L) := by grind
        have a5 : L * (B * B) = B * (B * L) := by grind
        have : (D * (B + value β x) : Int) ≤ 2 * (B * L) + B * (B * L) := by
          have : D * (B + value β x) ≤ 2 * (B * L) + B * (B * L) := by omega
          exact_mod_cast this
        have large : (B * L : Int) ≤ 2 * D := by exact_mod_cast large
        have D0 : (1 : Int) ≤ D := by
          have : 0 < B * L := Nat.mul_pos B0 L0
          omega
        omega
      have high : (value β u : Int) - value β x * D ≤ 8 * D := by
        rw [near]
        have a1 : L * (B * B) ≤ L * (Dh * (B + value β x + 2)) := Nat.mul_le_mul_left _ (by omega)
        have a2 : L * (Dh * (B + value β x + 2)) ≤ D * (B + value β x) + 2 * D := by
          have : D * (B + value β x) + 2 * D = Dl * (B + value β x + 2) + L * (Dh * (B + value β x + 2)) := by rw [cut]; grind
          omega
        have a3 : L * (B * B) = B * (B * L) := by grind
        have : (B * (B * L) : Int) ≤ D * (B + value β x) + 2 * D := by
          have : B * (B * L) ≤ D * (B + value β x) + 2 * D := by omega
          exact_mod_cast this
        omega
      have x0 : x ≠ [] := List.length_pos_iff.1 (by omega)
      have lt : value β u < β ^ x.length * D := by
        rw [xl, hB]
        have : B * (B * L) ≤ B * (2 * D) := Nat.mul_le_mul_left _ large
        have g : B * (2 * D) = 2 * (B * D) := by grind
        have g' : B * L * B = B * (B * L) := by grind
        have g'' : D * B = B * D := Nat.mul_comm _ _
        omega
      obtain ⟨sq, sr, s1, s2, sm1, sm2⟩ := hr x u d xm um hd x0 (List.length_pos_iff.1 (by omega)) (by omega) (by rw [hD]; exact lt) (by rw [hD]; exact low)
        (by rw [hD]; exact high)
      rw [hD] at sq sr
      generalize right x u d = s at *
      have D0 : 0 < D := by
        have : 0 < B * L := Nat.mul_pos B0 L0
        omega
      have e := Nat.div_add_mod' (value β u) D
      have nd := Nat.mod_lt (value β u) D0
      rw [← sq, ← sr] at e
      rw [← sr] at nd
      -- the product, and what's added above
      have lr : (s.2.drop l).length = h := by simp; omega
      have vr := value_drop sm2 l
      rw [hL] at vr
      obtain ⟨tv, tl, tm⟩ := hm (s.2.drop l) s.1 (sm2.drop l) sm1
      generalize mul (s.2.drop l) s.1 = t at *
      have r1 := Nat.div_mul_le_self (value β s.2) L
      have r2 := Nat.lt_div_mul_add (a := value β s.2) L0
      rw [← vr] at r1 r2
      obtain ⟨P, hP⟩ : ∃ P, β ^ (2 * h - l) = P := ⟨_, rfl⟩
      have hPL : P * L = B * B := by rw [← hP, ← hL, ← hB, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have P0 : 0 < P := hP ▸ Nat.pow_pos (by omega)
      have start : D * (B + value β s.1) + value β s.2 + 1 = B * (B * L) := by
        have g : B * L * B = B * (B * L) := by grind
        have g' : value β s.1 * D = D * value β s.1 := Nat.mul_comm _ _
        rw [Nat.mul_add]; omega
      have f1 := Nat.div_mul_le_self (value β (s.2.drop l) * (B + value β s.1)) P
      have f2 := Nat.lt_div_mul_add (a := value β (s.2.drop l) * (B + value β s.1)) P0
      obtain ⟨c1, c2, c3⟩ := newton_step (T := value β (s.2.drop l)) hβ rfl hLB small large start nd r1 (by rw [Nat.add_mul, Nat.one_mul]; exact r2) hPL f1
        (by rw [Nat.add_mul, Nat.one_mul]; exact f2)
      -- its limbs
      have tcut := value_take_drop (β := β) t h
      have tl' : (t.take h).length = h := by simp; omega
      have tv' := value_lt (tm.take h)
      rw [tl', hB] at tcut tv'
      obtain ⟨av, al, am⟩ := sum_right (show 1 < β by omega) (show (s.2.drop l).length ≤ (t.drop h).length by simp; omega) (tm.drop h) (sm2.drop l)
      have ltd : (t.drop h).length = h := by simp; omega
      rw [ltd, hB] at av
      generalize sum β (t.drop h) (s.2.drop l) = a at *
      have none : a.2 = false := by
        cases c : a.2
        · rfl
        · rw [c, Bool.toNat_true, Nat.mul_one] at av
          have g : value β (s.2.drop l) * (B + value β s.1) = value β (t.take h) + B * (value β (t.drop h) + value β (s.2.drop l)) := by
            rw [Nat.mul_add, ← tv, tcut]; grind
          rw [← av] at g
          have g' : B * (value β a.1 + B) = B * value β a.1 + B * B := Nat.mul_add _ _ _
          omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at av
      have whole : value β (t.take h ++ a.1) = value β (s.2.drop l) * (B + value β s.1) := by
        rw [value_append, tl', hB, av, Nat.mul_add, Nat.mul_add, ← tv, tcut]; grind
      have mw : Limbs β (t.take h ++ a.1) := Limbs.append.2 ⟨tm.take h, am⟩
      have lw : (t.take h ++ a.1).length = 2 * h := by simp [al]; omega
      have vF := value_drop mw (2 * h - l)
      rw [whole, hP] at vF
      have lF : ((t.take h ++ a.1).drop (2 * h - l)).length = l := by rw [List.length_drop, lw]; omega
      have total : value β ((t.take h ++ a.1).drop (2 * h - l) ++ s.1) = value β (s.2.drop l) * (B + value β s.1) / P + L * value β s.1 := by
        rw [value_append, lF, vF, hL]
      have X : B * L + value β ((t.take h ++ a.1).drop (2 * h - l) ++ s.1)
          = L * (B + value β s.1) + value β (s.2.drop l) * (B + value β s.1) / P := by
        rw [total]
        generalize value β (s.2.drop l) * (B + value β s.1) / P = F
        grind
      refine ⟨by rw [List.length_append, lF, s1, xl]; omega, Limbs.append.2 ⟨mw.drop _, sm1⟩, ?_, ?_⟩
      · rw [hD, hN, X]; exact c2
      · rw [hD, hN, X]; exact c3

/-! ## As many limbs of the quotient at once -/

/-- `x` is good enough for quotients of as many limbs by `d`, whatever the length of `d` is: what's asked of an inverse of its highest limbs. -/
structure Approximates (β : Nat) (d x : List Nat) : Prop where
  some : 1 ≤ x.length
  most : x.length ≤ d.length
  limbs : Limbs β x
  low : β ^ d.length * β ^ x.length ≤ value β d * (β ^ x.length + value β x) + 4 * value β d
  high : value β d * (β ^ x.length + value β x) ≤ β ^ d.length * β ^ x.length + 4 * value β d
  fits : value β d / β ^ (d.length - x.length) * (β ^ x.length + value β x) < β ^ x.length * β ^ x.length

/-- **The inverse of the highest limbs is good enough,** and so are its own highest limbs, for quotients of fewer. -/
theorem Inverts.approximates {β l k : Nat} (hβ : 1 < β) {d x : List Nat} (hd : Shifted β d) (h : Inverts β (d.drop (d.length - l)) x) (hl : l ≤ d.length)
    (k0 : 1 ≤ k) (hk : k ≤ l) : Approximates β d (x.drop (l - k)) := by
  obtain ⟨xl, xm, x1, x2⟩ := h
  have ld : (d.drop (d.length - l)).length = l := by simp; omega
  rw [ld] at xl x1 x2
  have small := value_lt hd.limbs
  have large := hd.large.2
  have vd := value_drop hd.limbs (d.length - l)
  have vx := value_drop xm (l - k)
  have lx : (x.drop (l - k)).length = k := by simp; omega
  have xv := value_lt xm
  rw [xl] at xv
  -- the powers of `β`: `N = S·K·R` for `S = β^(n-l)`, `K = β^k` and `R = β^(l-k)`
  obtain ⟨S, hS⟩ : ∃ S, β ^ (d.length - l) = S := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, β ^ k = K := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, β ^ (l - k) = R := ⟨_, rfl⟩
  have hl' : β ^ l = K * R := by rw [← hK, ← hR, ← Nat.pow_add]; congr 1; omega
  have hN : β ^ d.length = S * (K * R) := by rw [← hS, ← hl', ← Nat.pow_add]; congr 1; omega
  have hSR : β ^ (d.length - k) = S * R := by rw [← hS, ← hR, ← Nat.pow_add]; congr 1; omega
  have S0 : 0 < S := hS ▸ Nat.pow_pos (by omega)
  have K0 : 0 < K := hK ▸ Nat.pow_pos (by omega)
  have R0 : 0 < R := hR ▸ Nat.pow_pos (by omega)
  rw [hS] at vd
  rw [hR] at vx
  rw [hl'] at x1 x2 xv
  rw [hN] at small large
  -- the highest `l` limbs of the divisor, and the highest `k` of the inverse
  have d1 := Nat.div_mul_le_self (value β d) S
  have d2 := Nat.lt_div_mul_add (a := value β d) S0
  rw [← vd] at d1 d2
  have e1 := Nat.div_mul_le_self (value β x) R
  have e2 := Nat.lt_div_mul_add (a := value β x) R0
  rw [← vx] at e1 e2
  have all : value β d / (S * R) = value β (d.drop (d.length - l)) / R := by rw [vd, Nat.div_div_eq_div_mul]
  generalize value β (d.drop (d.length - l)) = Dl at *
  obtain ⟨y, hy⟩ : ∃ y, value β (x.drop (l - k)) = y := ⟨_, rfl⟩
  rw [hy] at vx e1 e2
  generalize value β x = X at *
  generalize hD : value β d = D at *
  have D0 : 0 < D := by
    have : 0 < S * (K * R) := Nat.mul_pos S0 (Nat.mul_pos K0 R0)
    omega
  -- `D·(K·R + X)` is `S·(K·R)²`, but for a few times `D·R`
  have up : D * (K * R + X) ≤ S * (K * R) * (K * R) + 4 * D := by
    have a1 : D * (K * R + X) ≤ (Dl * S + S) * (K * R + X) := Nat.mul_le_mul_right _ (by omega)
    have a2 : (Dl * S + S) * (K * R + X) = S * (Dl * (K * R + X)) + S * (K * R + X) := by grind
    have a3 : S * (Dl * (K * R + X)) ≤ S * (K * R * (K * R)) := Nat.mul_le_mul_left _ (Nat.le_of_lt x1)
    have a4 : S * (K * R + X) ≤ S * (2 * (K * R)) := Nat.mul_le_mul_left _ (by omega)
    have a5 : S * (2 * (K * R)) = 2 * (S * (K * R)) := by grind
    have a6 : S * (K * R * (K * R)) = S * (K * R) * (K * R) := by grind
    omega
  have down : S * (K * R) * (K * R) ≤ D * (K * R + X) + 2 * D := by
    have a1 : S * (K * R * (K * R)) ≤ S * (Dl * (K * R + X + 2)) := Nat.mul_le_mul_left _ (Nat.le_of_lt x2)
    have a2 : S * (Dl * (K * R + X + 2)) = Dl * S * (K * R + X + 2) := by grind
    have a3 : Dl * S * (K * R + X + 2) ≤ D * (K * R + X + 2) := Nat.mul_le_mul_right _ d1
    have a4 : D * (K * R + X + 2) = D * (K * R + X) + 2 * D := by grind
    have a5 : S * (K * R * (K * R)) = S * (K * R) * (K * R) := by grind
    omega
  have g1 : (K + y) * R = K * R + y * R := Nat.add_mul _ _ _
  refine ⟨by omega, by omega, xm.drop _, ?_, ?_, ?_⟩
  · rw [lx, hK, hN, hD, hy]
    apply Nat.le_of_mul_le_mul_right (c := R) _ R0
    have a1 : D * (K * R + X) ≤ D * ((K + y) * R + R) := Nat.mul_le_mul_left _ (by omega)
    have a2 : D * ((K + y) * R + R) = D * (K + y) * R + D * R := by grind
    have a3 : 2 * D ≤ 2 * (D * R) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ R0)
    have a4 : S * (K * R) * K * R = S * (K * R) * (K * R) := by grind
    have a5 : (D * (K + y) + 4 * D) * R = D * (K + y) * R + 4 * (D * R) := by grind
    omega
  · rw [lx, hK, hN, hD, hy]
    apply Nat.le_of_mul_le_mul_right (c := R) _ R0
    have a1 : D * ((K + y) * R) ≤ D * (K * R + X) := Nat.mul_le_mul_left _ (by omega)
    have a2 : D * ((K + y) * R) = D * (K + y) * R := by grind
    have a3 : D ≤ D * R := Nat.le_mul_of_pos_right _ R0
    have a4 : S * (K * R) * K * R = S * (K * R) * (K * R) := by grind
    have a5 : (S * (K * R) * K + 4 * D) * R = S * (K * R) * K * R + 4 * (D * R) := by grind
    omega
  · rw [lx, hK, hSR, hD, hy, all]
    apply Nat.lt_of_mul_lt_mul_right (a := R * R)
    have a1 : Dl / R * R ≤ Dl := Nat.div_mul_le_self _ _
    have a2 : Dl / R * R * ((K + y) * R) ≤ Dl * (K * R + X) := Nat.mul_le_mul a1 (by omega)
    generalize Dl / R = Dk at *
    have a3 : Dk * (K + y) * (R * R) = Dk * R * ((K + y) * R) := by grind
    have a4 : K * K * (R * R) = K * R * (K * R) := by grind
    omega

/-- `by_block`: as many limbs of the quotient of `u` by `d` as `x` has, the inverse of as many of the highest limbs of `d`. -/
def block (β : Nat) (right : List Nat → List Nat → List Nat → List Nat × List Nat) (mul : List Nat → List Nat → List Nat) (x u d : List Nat) :
    List Nat × List Nat :=
  let t := mul (u.drop d.length) x
  let s := right (sum β (t.drop x.length) (u.drop d.length)).1 u d
  (s.2, s.1)

/-- **`by_block` divides.** -/
theorem block_right {β : Nat} (hβ : 1 < β) {right : List Nat → List Nat → List Nat → List Nat × List Nat} (hr : PutsRight β right)
    {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul) {x u d : List Nat} (hd : Shifted β d) (hx : Approximates β d x) (hu : Limbs β u)
    (h : u.length = d.length + x.length) (lt : value β u < β ^ x.length * value β d) : Divides β u d (block β right mul x u d) := by
  obtain ⟨k0, kn, xm, low, high, fits⟩ := hx
  have lh : (u.drop d.length).length = x.length := by simp; omega
  have vh := value_drop hu d.length
  have hh := value_lt (hu.drop d.length)
  rw [lh] at hh
  have large := hd.large.2
  have small := value_lt hd.limbs
  obtain ⟨tv, tl, tm⟩ := hm (u.drop d.length) x (hu.drop _) xm
  simp only [block]
  generalize mul (u.drop d.length) x = t at *
  have ltd : (t.drop x.length).length = x.length := by simp; omega
  have vt := value_drop tm x.length
  obtain ⟨sv, sl, sm⟩ := sum_right hβ (show (u.drop d.length).length ≤ (t.drop x.length).length by omega) (tm.drop _) (hu.drop _)
  rw [ltd] at sv sl
  -- the highest limbs are no more than the divisor's
  have top : value β (u.drop d.length) ≤ value β d / β ^ (d.length - x.length) := by
    rw [vh, Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]
    apply Nat.le_of_mul_le_mul_left (c := β ^ x.length) _ (Nat.pow_pos (by omega))
    have e : β ^ d.length = β ^ x.length * β ^ (d.length - x.length) := by rw [← Nat.pow_add]; congr 1; omega
    have := Nat.div_mul_le_self (value β u) (β ^ d.length)
    generalize value β u / β ^ d.length = q at *
    have g : β ^ x.length * (q * β ^ (d.length - x.length)) = q * β ^ d.length := by rw [e]; grind
    omega
  generalize value β d / β ^ (d.length - x.length) = Dk at *
  have hU1 := Nat.div_mul_le_self (value β u) (β ^ d.length)
  have hU2 := Nat.lt_div_mul_add (a := value β u) (b := β ^ d.length) (Nat.pow_pos (by omega))
  rw [← vh] at hU1 hU2
  generalize u.drop d.length = v at *
  -- so the estimate has room
  have K0 : 0 < β ^ x.length := Nat.pow_pos (by omega)
  have q1 := Nat.div_mul_le_self (value β v * value β x) (β ^ x.length)
  have q2 := Nat.lt_div_mul_add (a := value β v * value β x) K0
  rw [← tv, ← vt] at q1 q2
  have none : (sum β (t.drop x.length) v).2 = false := by
    cases c : (sum β (t.drop x.length) v).2
    · rfl
    · rw [c, Bool.toNat_true, Nat.mul_one] at sv
      have a1 : value β v * (β ^ x.length + value β x) ≤ Dk * (β ^ x.length + value β x) := Nat.mul_le_mul_right _ top
      have a2 : value β v * (β ^ x.length + value β x) = value β v * β ^ x.length + value β t := by rw [tv]; grind
      have a3 := Nat.mul_le_mul_right (β ^ x.length) (show β ^ x.length ≤ value β (t.drop x.length) + value β v by omega)
      rw [Nat.add_mul] at a3
      omega
  rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at sv
  generalize (sum β (t.drop x.length) v).1 = q at *
  generalize hD : value β d = D at *
  generalize hK : β ^ x.length = K at *
  generalize β ^ d.length = N at *
  generalize value β (t.drop x.length) = F at *
  -- `q` is `v·(K + x)/K`, rounded down
  have b1 : value β q * K ≤ value β v * (K + value β x) := by rw [sv, Nat.add_mul, Nat.mul_add, ← tv]; omega
  have b2 : value β v * (K + value β x) < (value β q + 1) * K := by rw [sv, Nat.add_mul, Nat.add_mul, Nat.mul_add, ← tv]; omega
  have c1 : value β q * D ≤ value β v * N + 4 * D := by
    apply Nat.le_of_mul_le_mul_right (c := K) _ K0
    have a1 := Nat.mul_le_mul_right D b1
    have a2 := Nat.mul_le_mul_left (value β v) high
    have a3 : value β v * D ≤ K * D := Nat.mul_le_mul_right _ (Nat.le_of_lt hh)
    have g1 : value β q * D * K = value β q * K * D := by grind
    have g2 : value β v * (K + value β x) * D = value β v * (D * (K + value β x)) := by grind
    have g3 : value β v * (N * K + 4 * D) = value β v * N * K + 4 * (value β v * D) := by grind
    have g4 : (value β v * N + 4 * D) * K = value β v * N * K + 4 * (K * D) := by grind
    omega
  have c2 : value β v * N ≤ (value β q + 1) * D + 4 * D := by
    apply Nat.le_of_mul_le_mul_right (c := K) _ K0
    have a1 := Nat.mul_le_mul_right D (Nat.le_of_lt b2)
    have a2 := Nat.mul_le_mul_left (value β v) low
    have a3 : value β v * D ≤ K * D := Nat.mul_le_mul_right _ (Nat.le_of_lt hh)
    have g1 : (value β q + 1) * K * D = (value β q + 1) * D * K := by grind
    have g2 : value β v * (K + value β x) * D = value β v * (D * (K + value β x)) := by grind
    have g3 : value β v * (D * (K + value β x) + 4 * D) = value β v * (D * (K + value β x)) + 4 * (value β v * D) := by grind
    have g4 : ((value β q + 1) * D + 4 * D) * K = (value β q + 1) * D * K + 4 * (K * D) := by grind
    have g5 : value β v * (N * K) = value β v * N * K := by grind
    omega
  have c1 : (value β q * D : Int) ≤ value β v * N + 4 * D := by exact_mod_cast c1
  have c2 : (value β v * N : Int) ≤ value β q * D + 5 * D := by
    have : value β v * N ≤ value β q * D + 5 * D := by rw [Nat.add_mul] at c2; omega
    exact_mod_cast this
  have hU1 : (value β v * N : Int) ≤ value β u := by exact_mod_cast hU1
  have hU2 : (value β u : Int) < value β v * N + N := by exact_mod_cast hU2
  have large : (N : Int) ≤ 2 * D := by exact_mod_cast large
  obtain ⟨o, o', l1, l2, m1, m2⟩ := hr q u d sm hu hd (List.length_pos_iff.1 (by omega)) (List.length_pos_iff.1 (by omega)) (by omega) (by rw [sl, hD, hK]; exact lt)
    (by rw [hD]; omega) (by rw [hD]; omega)
  exact ⟨o, o', l2, (l1.trans sl).trans (by omega), m2, m1⟩

/-- How many limbs of the quotient of `i` limbs by a divisor of `n` are found at once: that's about half as many as the divisor has, and for a long quotient as
many, and about as many each time. -/
def part (n i : Nat) : Nat :=
  let up := fun a b => (a + b - 1) / b
  up i (up i (if 2 * n ≤ i then n else (n + 1) / 2))

theorem part_right {n i : Nat} (hn : 3 ≤ n) (hi : 2 ≤ i) : 2 ≤ part n i ∧ part n i ≤ n ∧ part n i ≤ i := by
  simp only [part]
  obtain ⟨most, hm⟩ : ∃ most, (if 2 * n ≤ i then n else (n + 1) / 2) = most := ⟨_, rfl⟩
  rw [hm]
  have m2 : 2 ≤ most ∧ most ≤ n := by rw [← hm]; split <;> omega
  obtain ⟨q, hq⟩ : ∃ q, (i + most - 1) / most = q := ⟨_, rfl⟩
  rw [hq]
  have q1 := Nat.div_mul_le_self (i + most - 1) most
  have q2 := Nat.lt_div_mul_add (a := i + most - 1) (b := most) (by omega)
  rw [hq] at q1 q2
  have q0 : 0 < q := by
    apply Nat.pos_of_ne_zero; intro z; subst z; omega
  -- fewer than the quotient has, as there are two at least each time
  have less : q < i := by
    apply Decidable.byContradiction; intro h
    have a := Nat.mul_le_mul_right most (show i ≤ q by omega)
    have b : i * 2 ≤ i * most := Nat.mul_le_mul_left i m2.1
    have c : (i - 1) * 2 ≤ (i - 1) * most := Nat.mul_le_mul_left _ m2.1
    have d : i * most = (i - 1) * most + most := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le q0]; omega
  · refine Nat.le_trans (Nat.le_of_lt_succ ?_) m2.2
    rw [Nat.div_lt_iff_lt_mul q0, Nat.succ_mul, Nat.mul_comm most q]; omega
  · refine Nat.le_of_lt_succ ?_
    rw [Nat.div_lt_iff_lt_mul q0, Nat.succ_mul]
    have : i ≤ i * q := Nat.le_mul_of_pos_right i q0
    omega

/-- `by_inverse` with `d`'s inverse for so many limbs of the quotient at once, from the highest ones on, the first time what's over. -/
def byInverse (β : Nat) (inv : List Nat → List Nat) (right : List Nat → List Nat → List Nat → List Nat × List Nat) (mul : List Nat → List Nat → List Nat)
    (u d : List Nat) : List Nat × List Nat :=
  let i := u.length - d.length
  let l := part d.length i
  let x := inv (d.drop (d.length - l))
  blocks (fun w => block β right mul (x.drop (l - (w.length - d.length))) w d) l i i u

/-- `by_inverse` with `CUT`: the same for a quotient alone, by as many limbs of `d` as count. -/
def quotientByInverse (β : Nat) (inv : List Nat → List Nat) (right : List Nat → List Nat → List Nat → List Nat × List Nat)
    (mul : List Nat → List Nat → List Nat) (u d : List Nat) : List Nat × List Nat :=
  let i := u.length - d.length
  let l := part d.length i
  let x := inv (d.drop (d.length - l))
  byHalves β 1 (fun i => i - if i % l = 0 then l else i % l) (fun w d => block β right mul (x.drop (l - (w.length - d.length))) w d) (fun u => (u, [])) d i i u

/-- `long` says yes for a divisor of three limbs or more and a quotient of two or more alone. -/
def Enough (long : Nat → Nat → Bool) : Prop := ∀ n i, long n i = true → 3 ≤ n ∧ 2 ≤ i

/-- **`by_inverse` divides,** -/
theorem byInverse_right {β : Nat} (hβ : 1 < β) {long : Nat → Nat → Bool} (hl : Enough long) {inv : List Nat → List Nat}
    (hi : ∀ d, Shifted β d → Inverts β d (inv d)) {right : List Nat → List Nat → List Nat → List Nat × List Nat} (hr : PutsRight β right)
    {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul) : RightFor β long (byInverse β inv right mul) := by
  intro u d g hd hu h lt
  obtain ⟨n3, i2⟩ := hl _ _ g
  obtain ⟨l2, ln, li⟩ := part_right n3 i2
  simp only [byInverse]
  generalize part d.length (u.length - d.length) = l at *
  have hx := hi _ (hd.drop (p := d.length - l) (by omega)).1
  refine blocks_right hd (by omega) ?_ _ _ (Nat.le_refl _) (by omega) hu lt
  intro w hw h1 h2 lt
  have hx := hx.approximates hβ hd ln (k := w.length - d.length) (by omega) (by omega)
  have lx : (inv (d.drop (d.length - l))).length = l := by rw [(hi _ (hd.drop (p := d.length - l) (by omega)).1).length]; simp; omega
  have lx : ((inv (d.drop (d.length - l))).drop (l - (w.length - d.length))).length = w.length - d.length := by rw [List.length_drop, lx]; omega
  exact block_right hβ hr hm hd hx hw (by omega) (by rw [lx]; exact lt)

/-- **and finds a quotient alone.** -/
theorem quotientByInverse_right {β : Nat} (hβ : 1 < β) {alone : Nat → Nat → Bool} (hl : Enough alone) {inv : List Nat → List Nat}
    (hi : ∀ d, Shifted β d → Inverts β d (inv d)) {right : List Nat → List Nat → List Nat → List Nat × List Nat} (hr : PutsRight β right)
    {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul) {u d : List Nat} (g : alone d.length (u.length - d.length) = true)
    (hd : Shifted β d) (hu : Limbs β u) (h : d.length ≤ u.length) : Finds β u d (quotientByInverse β inv right mul u d) := by
  obtain ⟨n3, i2⟩ := hl _ _ g
  obtain ⟨l2, ln, li⟩ := part_right n3 i2
  simp only [quotientByInverse]
  generalize part d.length (u.length - d.length) = l at *
  have hx := hi _ (hd.drop (p := d.length - l) (by omega)).1
  have lx : (inv (d.drop (d.length - l))).length = l := by rw [hx.length]; simp; omega
  have step (i : Nat) (o : i = 0 ∨ l ≤ i) (i1 : 1 ≤ i) : let k := if i % l = 0 then l else i % l
      1 ≤ k ∧ k ≤ l ∧ k ≤ i ∧ (i - k = 0 ∨ l ≤ i - k) := by
    have m := Nat.mod_lt i (show 0 < l by omega)
    have e := Nat.div_add_mod i l
    have q : 1 ≤ i / l := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have q' : l * 1 ≤ l * (i / l) := Nat.mul_le_mul_left l q
    simp only
    split
    · rename_i z
      refine ⟨by omega, Nat.le_refl _, by omega, ?_⟩
      by_cases one : i / l = 1
      · left; rw [one] at e; omega
      · right
        have : l * 2 ≤ l * (i / l) := Nat.mul_le_mul_left l (by omega)
        omega
    · omega
  refine byHalves_right hd (Nat.le_refl _) (ok := fun i => i = 0 ∨ l ≤ i) (fun i o i1 => ?_) ?_ (fun i u _ i0 hu h => finds_none (by omega) (by omega)) _ _
    (Nat.le_refl _) (.inr li) hu (by omega)
  · have := step i o i1
    simp only at this
    generalize (if i % l = 0 then l else i % l) = k at *
    exact ⟨by omega, this.2.2.2⟩
  · intro i w o i1 hw h lt
    have := step i o i1
    simp only at this
    generalize (if i % l = 0 then l else i % l) = k at *
    obtain ⟨k1, kl, ki, o'⟩ := this
    have hd' := (hd.drop (p := d.length - (i + 1)) (by omega)).1
    have ld : (d.drop (d.length - (i + 1))).length = d.length - (d.length - (i + 1)) := by simp
    -- the highest limbs of the divisor that count have the same highest ones
    have same : (d.drop (d.length - (i + 1))).drop ((d.drop (d.length - (i + 1))).length - l) = d.drop (d.length - l) := by
      rw [List.drop_drop]; congr 1; omega
    have wl : w.length - (d.drop (d.length - (i + 1))).length = k := by omega
    have hx := (show Inverts β ((d.drop (d.length - (i + 1))).drop ((d.drop (d.length - (i + 1))).length - l)) _ by rw [same]; exact hx).approximates hβ hd'
      (by omega) (k := k) (by omega) kl
    have lx : ((inv (d.drop (d.length - l))).drop (l - k)).length = k := by rw [List.length_drop, lx]; omega
    simp only [wl]
    exact block_right hβ hr hm hd' hx hw (by omega) (by rw [lx]; exact (show i - (i - k) = k by omega) ▸ lt)

/-! ## All of it -/

/-- `wrapped` is right (`wrappedF_right`), whichever numbers of pieces it takes, for numbers no longer than its length. -/
theorem wrappedF_wraps {halves : Nat} {sh : Nat → Option (Nat × Nat)} (hs : Shapes 64 sh) {mul : List Nat → List Nat → List Nat}
    (hm : Multiplies (2 ^ 64) mul) : Wraps (2 ^ 64) (fun a b m => wrappedF 64 halves sh mul (m + 1) m a (some b)) := by
  intro a b m ha hb la lb m1
  obtain ⟨l, mm, v⟩ := wrappedF_right (halves := halves) (by decide) hs hm (m + 1) (n := m) (by omega) (by omega) ha la (b := some b)
    (fun c e => by cases e; exact ⟨hb, lb⟩)
  simp only [Option.getD_some] at v
  refine ⟨⟨-((value (2 ^ 64) a * value (2 ^ 64) b / ((2 ^ 64) ^ m - 1) : Nat) : Int), ?_⟩, l, mm⟩
  rw [v]
  have d := Nat.mod_add_div (value (2 ^ 64) a * value (2 ^ 64) b) ((2 ^ 64) ^ m - 1)
  have one : 1 ≤ (2 ^ 64) ^ m := Nat.one_le_pow _ _ (by decide)
  have e : (((2 ^ 64) ^ m - 1 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) ^ m - 1 := by
    have : (((2 ^ 64) ^ m : Nat) : Int) = ((2 ^ 64 : Nat) : Int) ^ m := Int.natCast_pow _ _
    omega
  rw [← e, ← Int.natCast_mul]
  generalize value (2 ^ 64) a * value (2 ^ 64) b = P at *
  generalize (2 ^ 64) ^ m - 1 = N at *
  generalize P / N = Q at *
  generalize P % N = R at *
  have : ((N * Q : Nat) : Int) = (N : Int) * Q := Int.natCast_mul _ _
  rw [Int.mul_neg, ← this]
  omega

/-- `takes_inverse`: from `shortest` limbs of the divisor on; from `longer` limbs of it on from `early` limbs of the quotient, and below that from `late`; and
from half as many as the divisor has. -/
def takesInverse (shortest longer early late n k : Nat) : Bool :=
  decide (shortest ≤ n) && decide (max (if longer ≤ n then early else late) ((n + 1) / 2) ≤ k)

theorem takesInverse_enough {shortest longer early late : Nat} (h : 4 ≤ shortest) : Enough (takesInverse shortest longer early late) := by
  intro n k g
  simp only [takesInverse, Bool.and_eq_true, decide_eq_true_eq] at g
  omega

/-- The code's `divide_by`, very long numbers by an inverse included, which is found by a division in its turn: so many `levels` of that, and none in the last
one. (In the code the inverse is found by a division for fewer limbs than ever take one, so that one level is all there is.) -/
def divideByAll (β : Nat) (rows long : Nat → Nat → Bool) (newton : Nat) (right : List Nat → List Nat → List Nat → List Nat × List Nat)
    (mul : List Nat → List Nat → List Nat) (depth fuel : Nat) : (levels : Nat) → List Nat → List Nat → List Nat × List Nat
  | 0, u, d => divideBy β rows (fun _ _ => false) (fun _ _ => ([], [])) mul (inverse β d) depth u d
  | levels + 1, u, d =>
    divideBy β rows long (byInverse β (invert β newton (divideByAll β rows long newton right mul depth fuel levels) right mul fuel) right mul) mul
      (inverse β d) depth u d

/-- **The code's `divide_by` divides,** with however many levels. -/
theorem divideByAll_right {β : Nat} (hβ : 20 ≤ β) (rows : Nat → Nat → Bool) {long : Nat → Nat → Bool} (hl : Enough long) {newton : Nat} (hn : 3 ≤ newton)
    {right : List Nat → List Nat → List Nat → List Nat × List Nat} (hr : PutsRight β right) {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul)
    (depth fuel : Nat) : ∀ levels, Right β (divideByAll β rows long newton right mul depth fuel levels)
  | 0 => fun u d hd hu h lt => divideBy_right rows _ (fun _ _ g => by simp at g) hm depth hd hu h lt
  | levels + 1 => fun u d hd hu h lt =>
    divideBy_right rows long (byInverse_right (by omega) hl
      (fun d hd => invert_right (by omega) hn (divideByAll_right hβ rows hl hn hr hm depth fuel levels) hr hm fuel hd) hr hm) hm depth hd hu h lt

/-- **Every quotient and every remainder that the code finds is Lean's,** of any two numbers, with the products that the code computes (`Whole.lean`), modulo
`β^m − 1` too, and the inverses that it finds; whatever the lengths are at which each way is taken, and so the code's (`Tie.lean`). Nothing is taken as given
but the room. -/
theorem divisions_right {ways : Ways} (hc : 2 ≤ ways.cuts) (rows : Nat → Nat → Bool) {long alone : Nat → Nat → Bool} (hl : Enough long) (hal : Enough alone)
    {newton : Nat} (hn : 3 ≤ newton) {same : List Nat → List Nat → Bool} (hs : ∀ x y, same x y = true → x = y) (cost pick : Nat → Nat)
    (key : Nat → Nat → Nat → Nat) (fours sixes wide pdepth depth fuel levels : Nat) (apart : Bool) {a b : List Nat} (ha : Limbs (2 ^ 64) a) (hb : Limbs (2 ^ 64) b)
    (nb : Normal b) (b0 : b ≠ []) (room : 2 * digits a b < 2 ^ 64) :
    let mul := product (.code same cost pick key) pdepth
    let right := putRight (2 ^ 64) (fun a b m => wrappedF 64 96 (shapeF pick 224 13) mul (m + 1) m a (some b)) (lengthF cost) 8
    let inv := invert (2 ^ 64) newton (divideByAll (2 ^ 64) rows long newton right mul depth fuel levels) right mul fuel
    let f := fun u d => divideBy (2 ^ 64) rows long (byInverse (2 ^ 64) inv right mul) mul (inverse (2 ^ 64) d) depth u d
    let g := fun u d => quotientBy (2 ^ 64) ways.cuts alone (quotientByInverse (2 ^ 64) inv right mul) f u d (inverse (2 ^ 64) d)
    let byWays := fun a b => (if apart then quotient 64 ways g mul a b else (both 64 ways f g mul a b).2, (both 64 ways f g mul a b).1)
    value (2 ^ 64) (divMag 64 (remLimb 64 fours sixes wide) byWays a b).1 = value (2 ^ 64) a / value (2 ^ 64) b
      ∧ value (2 ^ 64) (divMag 64 (remLimb 64 fours sixes wide) byWays a b).2 = value (2 ^ 64) a % value (2 ^ 64) b := by
  have hm := everyProduct_right hs cost pick key pdepth
  have hr : PutsRight (2 ^ 64) (putRight (2 ^ 64) (fun a b m => wrappedF 64 96 (shapeF pick 224 13) (product (.code same cost pick key) pdepth) (m + 1) m a (some b))
      (lengthF cost) 8) :=
    put_right_puts_right (by decide) (wrappedF_wraps (shapeF_shapes (by decide) (by decide)) hm) (lengthF_room cost) (Nat.le_refl _)
  have hi := fun d (hd : Shifted (2 ^ 64) d) => invert_right (by decide) hn (divideByAll_right (by decide) rows hl hn hr hm depth fuel levels) hr hm fuel hd
  exact quotients_and_remainders (by decide) (fun a d ha hd lt => remLimb_right (by decide) ha hd lt) hc rows long alone (byInverse_right (by decide) hl hi hr hm)
    (fun u d g hd hu h => quotientByInverse_right (by decide) hal hi hr hm g hd hu h) depth hm apart ha hb nb b0 room

end BigNumbers

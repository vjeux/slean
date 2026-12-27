import BigNumbers.LongDivision

/-!
# Quotients and remainders of any two numbers

A quotient alone from the highest limbs of both numbers (`estimate_right`), what it leaves (`leave_right`), a division in place (`divideInPlace_right`), and with
these every quotient and every remainder: `quotients_and_remainders`.

**What's taken as it says it is, and tested:** the products (`Multiplies`; `products_are_the_schoolbooks`). The lengths at which another way begins can be
chosen as one likes: the theorems are for all of them (`Ways`, `rows`).

| here | in the code | as read |
|---|---|---|
| `divideInPlace` | `engines/slean-base/src/mag/div.rs` `divide` | `888f40fe` |
| `shiftedFrom` | `engines/slean-base/src/mag/div.rs` `shifted` | `dba09371` |
| `divisorFrom` | `engines/slean-base/src/mag/div.rs` `divisor` | `8341ade1` |
| `estimate` | `engines/slean-base/src/mag/div.rs` `estimate` | `d490e93a` |
| `estimate` | `engines/slean-base/src/mag/div.rs` `by_highest` | `a5bd6a12` |
| `leaveRows`, `leave` | `engines/slean-base/src/mag/div.rs` `leave` | `b78134e4` |
| `Ways.short`, any | `engines/slean-base/src/mag/div.rs` `is_short` | `eb3ddae8` |
| `both` | `engines/slean-base/src/mag/div.rs` `both` | `f357bd0d` |
-/

namespace BigNumbers

/-! ## The highest limbs -/

/-- `shifted`: `n` limbs of `a·2^s`, from the `p`-th one on. -/
def shiftedFrom (w s : Nat) (a : List Nat) (p n : Nat) : List Nat := ((shiftedLimbs w s a).drop p).take n

theorem shiftedFrom_right {w s : Nat} (hs : s < w) {a : List Nat} (ha : Limbs (2 ^ w) a) {p n : Nat} (h : p + n ≤ a.length + 1)
    (lt : value (2 ^ w) a * 2 ^ s < (2 ^ w) ^ (p + n)) :
    value (2 ^ w) (shiftedFrom w s a p n) = value (2 ^ w) a * 2 ^ s / (2 ^ w) ^ p ∧ (shiftedFrom w s a p n).length = n
      ∧ Limbs (2 ^ w) (shiftedFrom w s a p n) := by
  obtain ⟨v, l, m⟩ := shiftedLimbs_right hs ha
  simp only [shiftedFrom]
  generalize shiftedLimbs w s a = ls at *
  refine ⟨?_, by simp; omega, (m.drop p).take n⟩
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have e := value_drop m p
  have cut := value_take_drop (β := 2 ^ w) (ls.drop p) n
  have lt' : ((ls.drop p).take n).length = n := by simp; omega
  have small : value (2 ^ w) (ls.drop p) < (2 ^ w) ^ n := by
    rw [e, v, Nat.div_lt_iff_lt_mul (Nat.pow_pos hβ), ← Nat.pow_add, Nat.add_comm n]; exact lt
  rw [lt'] at cut
  have z : value (2 ^ w) ((ls.drop p).drop n) = 0 := by
    apply Nat.eq_zero_of_not_pos; intro h
    have := Nat.le_mul_of_pos_right ((2 ^ w) ^ n) h
    omega
  rw [z, Nat.mul_zero, Nat.add_zero] at cut
  rw [← cut, e, v]

/-- `divisor`: the limbs of `b·2^s` from the `p`-th one on, which are the divisor's own where there's nothing to shift. -/
def divisorFrom (w s : Nat) (b : List Nat) (p : Nat) : List Nat := if s = 0 then b.drop p else shiftedFrom w s b p (b.length - p)

theorem divisorFrom_right {w s : Nat} (hs : s < w) {b : List Nat} (hb : Limbs (2 ^ w) b) {p : Nat} (h : p ≤ b.length)
    (lt : value (2 ^ w) b * 2 ^ s < (2 ^ w) ^ b.length) :
    value (2 ^ w) (divisorFrom w s b p) = value (2 ^ w) b * 2 ^ s / (2 ^ w) ^ p ∧ (divisorFrom w s b p).length = b.length - p
      ∧ Limbs (2 ^ w) (divisorFrom w s b p) := by
  simp only [divisorFrom]
  split
  · rename_i z
    subst z
    exact ⟨by rw [value_drop hb, Nat.pow_zero, Nat.mul_one], List.length_drop, hb.drop p⟩
  · exact shiftedFrom_right hs hb (by omega) (by rw [show p + (b.length - p) = b.length by omega]; exact lt)

/-- A number that's at least half of the numbers of its length has the top bit set. -/
theorem top_of_large {β h : Nat} (even : β = 2 * h) {d : List Nat} (hd : Limbs β d) (h1 : 1 ≤ d.length) (large : β ^ d.length ≤ 2 * value β d) :
    Top β (d.getD (d.length - 1) 0) := by
  have hβ : 0 < β := by
    apply Nat.pos_of_ne_zero; intro z
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos h1
    have := hd x hx; omega
  refine ⟨?_, getD_lt hd hβ _⟩
  have t := top_limb hd (k := d.length - 1) (by omega) (by have := value_lt hd; rw [show d.length - 1 + 1 = d.length by omega]; exact this)
  have v := value_lt (hd.take (d.length - 1))
  have l : (d.take (d.length - 1)).length = d.length - 1 := by simp
  rw [l] at v
  have e : β ^ d.length = β ^ (d.length - 1) * β := by rw [← Nat.pow_succ]; congr 1; omega
  generalize d.getD (d.length - 1) 0 = top at *
  have : β < 2 * (top + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := β ^ (d.length - 1))
    have x : β ^ (d.length - 1) * (2 * (top + 1)) = 2 * (β ^ (d.length - 1) * top) + 2 * β ^ (d.length - 1) := by grind
    rw [x, ← e]; omega
  omega

/-- What the shift makes of the divisor: a number of the same length with the top bit set. -/
theorem shifted_divisor {w : Nat} {b : List Nat} (hb : Limbs (2 ^ w) b) (nb : Normal b) (h : 1 ≤ b.length) :
    let s := leading w (b.getD (b.length - 1) 0)
    s < w ∧ value (2 ^ w) b * 2 ^ s < (2 ^ w) ^ b.length ∧ (2 ^ w) ^ b.length ≤ 2 * (value (2 ^ w) b * 2 ^ s) ∧ 0 < value (2 ^ w) b := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have top0 : 0 < b.getD (b.length - 1) 0 := by
    apply Nat.pos_of_ne_zero; intro z
    apply nb
    rw [List.getLast?_eq_getElem?]
    rw [List.getD, List.getElem?_eq_getElem (by omega)] at z
    rw [List.getElem?_eq_getElem (by omega)]
    simpa using z
  have t := top_limb hb (k := b.length - 1) (by omega) (by have := value_lt hb; rw [show b.length - 1 + 1 = b.length by omega]; exact this)
  have v := value_lt (hb.take (b.length - 1))
  have l : (b.take (b.length - 1)).length = b.length - 1 := by simp
  rw [l] at v
  have e : (2 ^ w) ^ b.length = (2 ^ w) ^ (b.length - 1) * 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  obtain ⟨hs, lt, norm⟩ := leading_right top0 (getD_lt hb hβ (b.length - 1))
  simp only
  generalize b.getD (b.length - 1) 0 = top at *
  generalize leading w top = s at *
  have pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have posN : 0 < (2 ^ w) ^ (b.length - 1) := Nat.pow_pos hβ
  refine ⟨hs, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ : 2 ^ s ∣ 2 ^ w := Nat.pow_dvd_pow 2 (Nat.le_of_lt hs)
    have : top + 1 ≤ c := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ s)
      rw [Nat.mul_comm c, ← hc]; exact lt
    have x : (2 ^ w) ^ (b.length - 1) * (top + 1) * 2 ^ s ≤ (2 ^ w) ^ (b.length - 1) * c * 2 ^ s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    have y : (2 ^ w) ^ (b.length - 1) * c * 2 ^ s = (2 ^ w) ^ (b.length - 1) * 2 ^ w := by rw [Nat.mul_assoc, Nat.mul_comm c, ← hc]
    have z : value (2 ^ w) b * 2 ^ s < (2 ^ w) ^ (b.length - 1) * (top + 1) * 2 ^ s := by
      apply Nat.mul_lt_mul_of_pos_right _ pos
      rw [t, Nat.mul_succ]; omega
    rw [e, ← y]; omega
  · rw [e]
    have x : (2 ^ w) ^ (b.length - 1) * 2 ^ w ≤ (2 ^ w) ^ (b.length - 1) * (2 * (top * 2 ^ s)) := Nat.mul_le_mul_left _ norm
    have y : (2 ^ w) ^ (b.length - 1) * (2 * (top * 2 ^ s)) = 2 * ((2 ^ w) ^ (b.length - 1) * top * 2 ^ s) := by grind
    have z : (2 ^ w) ^ (b.length - 1) * top * 2 ^ s ≤ value (2 ^ w) b * 2 ^ s := Nat.mul_le_mul_right _ (by rw [t]; omega)
    omega
  · rw [t]; have := Nat.mul_pos posN top0; omega

/-- `estimate` and `by_highest`: the quotient of `a` by `b` or one more, from the highest limbs alone, and whether it's sure to be the quotient. `g` finds a
quotient alone from the highest limbs of both (`quotient_by`). -/
def estimate (w : Nat) (g : List Nat → List Nat → List Nat × List Nat) (a b : List Nat) : List Nat × Bool :=
  let k := digits a b
  let m := min b.length (k + 1)
  let s := leading w (b.getD (b.length - 1) 0)
  let d := divisorFrom w s b (b.length - m)
  let u := shiftedFrom w s a (b.length - m) (m + k)
  let r := g u d
  (r.2, decide (k < r.1.getD (m - 1) 0))

/-- **`estimate` gives the quotient, or one more, and says when it's sure.** (A quotient has fewer than `β/2` limbs, as no memory would hold it.) -/
theorem estimate_right {w : Nat} (hw : 0 < w) {g : List Nat → List Nat → List Nat × List Nat} (hg : FindsAll (2 ^ w) g) {a b : List Nat}
    (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (nb : Normal b) (h2 : 2 ≤ b.length) (hk : 0 < digits a b) (room : 2 * digits a b < 2 ^ w) :
    let r := estimate w g a b
    (value (2 ^ w) r.1 = value (2 ^ w) a / value (2 ^ w) b ∨ value (2 ^ w) r.1 = value (2 ^ w) a / value (2 ^ w) b + 1)
      ∧ (r.2 = true → value (2 ^ w) r.1 = value (2 ^ w) a / value (2 ^ w) b) ∧ r.1.length = digits a b ∧ Limbs (2 ^ w) r.1 := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have b0 : b ≠ [] := by intro z; rw [z] at h2; simp at h2
  obtain ⟨lt, hlen⟩ := digits_right ha hb nb b0
  obtain ⟨hs, small, large, v0⟩ := shifted_divisor hb nb (by omega)
  simp only [estimate]
  generalize digits a b = k at *
  generalize leading w (b.getD (b.length - 1) 0) = s at *
  have pos : 0 < 2 ^ s := Nat.two_pow_pos s
  obtain ⟨m, hm⟩ : ∃ m, min b.length (k + 1) = m := ⟨_, rfl⟩
  rw [hm]
  obtain ⟨p, hp⟩ : ∃ p, b.length - m = p := ⟨_, rfl⟩
  rw [hp]
  have hP : 0 < (2 ^ w) ^ p := Nat.pow_pos hβ
  -- both numbers, shifted
  obtain ⟨B, hB⟩ : ∃ B, value (2 ^ w) b * 2 ^ s = B := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, value (2 ^ w) a * 2 ^ s = A := ⟨_, rfl⟩
  have quot : value (2 ^ w) a / value (2 ^ w) b = A / B := by rw [← hA, ← hB, Nat.mul_div_mul_right _ _ pos]
  have ltA : A < (2 ^ w) ^ k * B := by
    rw [← hA, ← hB, ← Nat.mul_assoc, Nat.mul_comm ((2 ^ w) ^ k)]; exact Nat.mul_lt_mul_of_pos_right lt pos
  have ltA' : A < (2 ^ w) ^ (p + (m + k)) := by
    have : (2 ^ w) ^ k * B ≤ (2 ^ w) ^ k * (2 ^ w) ^ b.length := Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.pow_add, show k + b.length = p + (m + k) by omega] at this
    omega
  obtain ⟨vd, ld, md⟩ := divisorFrom_right hs hb (p := p) (by omega) small
  rw [show b.length - p = m by omega] at ld
  obtain ⟨vu, lu, mu⟩ := shiftedFrom_right hs ha (p := p) (n := m + k) (by omega) (by rw [hA]; exact ltA')
  rw [hB] at vd small large
  rw [hA] at vu
  generalize divisorFrom w s b p = d at *
  generalize shiftedFrom w s a p (m + k) = u at *
  have hd : Shifted (2 ^ w) d := by
    refine ⟨md, by omega, ?_⟩
    have even : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    refine top_of_large even md (by omega) ?_
    rw [ld, vd]
    have e1 : (2 ^ w) ^ b.length = 2 * (2 ^ (w - 1) * (2 ^ w) ^ (m - 1) * (2 ^ w) ^ p) := by
      have x : (2 ^ w) ^ b.length = 2 ^ w * ((2 ^ w) ^ (m - 1) * (2 ^ w) ^ p) := by rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
      rw [x]; conv => lhs; rw [even]
      grind
    have e2 : (2 ^ w) ^ m = 2 * (2 ^ (w - 1) * (2 ^ w) ^ (m - 1)) := by
      have x : (2 ^ w) ^ m = 2 ^ w * (2 ^ w) ^ (m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [x]; conv => lhs; rw [even]
      grind
    have : 2 ^ (w - 1) * (2 ^ w) ^ (m - 1) ≤ B / (2 ^ w) ^ p := by rw [Nat.le_div_iff_mul_le hP]; omega
    omega
  have near := hg u d hd mu (by omega) ((2 ^ w) ^ p) (A % (2 ^ w) ^ p) (B % (2 ^ w) ^ p) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) (by
      by_cases g : k < m
      · right; omega
      · left; have : p = 0 := by omega
        rw [this]; rfl) (by rw [vu, vd, Nat.mod_add_div, Nat.mod_add_div, lu, ld, Nat.add_sub_cancel_left]; exact ltA)
  rw [vu, vd, Nat.mod_add_div, Nat.mod_add_div, lu, ld, Nat.add_sub_cancel_left, ← Nat.pow_add, show p + (m - 1) = b.length - 1 by omega] at near
  obtain ⟨near, _, l, mm⟩ := near
  obtain ⟨one, sure⟩ := near.right (by
    have x : 2 * k * (2 ^ w) ^ (b.length - 1) < 2 ^ w * (2 ^ w) ^ (b.length - 1) := Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos hβ)
    have y : 2 ^ w * (2 ^ w) ^ (b.length - 1) = (2 ^ w) ^ b.length := by rw [← Nat.pow_succ']; congr 1; omega
    have z : 2 * k * (2 ^ w) ^ (b.length - 1) = 2 * (k * (2 ^ w) ^ (b.length - 1)) := by grind
    omega)
  rw [quot]
  exact ⟨one, fun h => sure (Nat.le_of_lt (of_decide_eq_true h)), l, mm⟩

/-! ## What a quotient leaves -/

/-- `leave`'s rows: from the lowest limbs of what's left, as many as the divisor `b` has and one more, which is `above`, each limb of the quotient times `b`
is taken, from its place `i` on, as far as they go. -/
def leaveRows (β : Nat) (b : List Nat) : (i : Nat) → (q r : List Nat) → (above : Nat) → List Nat × Nat
  | i, x :: q, r, above =>
    if b.length < i then (r, above) else
    let s := subMul β (r.drop i) (b.take (b.length - i)) x
    let above := (above + β - s.2) % β
    let above := match b.drop (b.length - i) with
      | [] => above
      | y :: _ => (above + β - x * y % β) % β
    leaveRows β b (i + 1) q (r.take i ++ s.1) above
  | _, [], r, above => (r, above)

/-- `leave`: `a - b·q`, for a `q` that's the quotient or one more, and the quotient. -/
def leave (β few : Nat) (mul : List Nat → List Nat → List Nat) (a b q : List Nat) : List Nat × List Nat :=
  let above := a.getD b.length 0
  let s := if q.length < few then leaveRows β b 0 q (a.take b.length) above
    else
      let t := mul q b
      let x := difference β (a.take b.length) (t.take b.length)
      (x.1, ((above + β - t.getD b.length 0) % β + β - x.2.toNat) % β)
  if s.2 ≠ 0 then ((sum β s.1 b).1, (difference β q [1]).1) else (s.1, q)

theorem leaveRows_right {β : Nat} {b : List Nat} (hb : Limbs β b) (i : Nat) {q r : List Nat} {above : Nat} (hq : Limbs β q) (hr : Limbs β r)
    (h : r.length = b.length) (ha : above < β) :
    let s := leaveRows β b i q r above
    (∃ c : Int, (value β s.1 + β ^ b.length * s.2 : Int) = value β r + β ^ b.length * above - β ^ i * value β q * value β b + β ^ (b.length + 1) * c)
      ∧ s.1.length = b.length ∧ Limbs β s.1 ∧ s.2 < β := by
  have hβ : 0 < β := by omega
  induction q generalizing i r above with
  | nil => exact ⟨⟨0, by simp [leaveRows, value]⟩, h, hr, ha⟩
  | cons x q ih =>
    obtain ⟨hx, hq⟩ := Limbs.cons.1 hq
    simp only [leaveRows]
    split
    · -- nothing of it is as low
      rename_i hi
      refine ⟨⟨β ^ (i - (b.length + 1)) * value β (x :: q) * value β b, ?_⟩, h, hr, ha⟩
      have e : (β : Int) ^ i = β ^ (b.length + 1) * β ^ (i - (b.length + 1)) := by rw [← Int.pow_add]; congr 1; omega
      simp only
      rw [e]; grind
    · rename_i hi
      have hi : i ≤ b.length := by omega
      have l1 : (r.drop i).length = b.length - i := by simp; omega
      have l2 : (b.take (b.length - i)).length = b.length - i := by simp
      have l3 : (r.take i).length = i := by simp; omega
      obtain ⟨v, l, m, u⟩ := subMul_right hx (l1.trans l2.symm) (hr.drop i) (hb.take (b.length - i))
      have bcut := value_take_drop (β := β) b (b.length - i)
      have rcut := value_take_drop (β := β) r i
      rw [l2] at bcut
      rw [l3] at rcut
      rw [l1] at v l
      generalize subMul β (r.drop i) (b.take (b.length - i)) x = s at *
      have pow : (β : Int) ^ b.length = β ^ i * β ^ (b.length - i) := by rw [← Int.pow_add]; congr 1; omega
      have pow1 : (β : Int) ^ (b.length + 1) = β ^ b.length * β := Int.pow_succ _ _
      -- the limb above, after both of its steps
      obtain ⟨above', ab, c2, e2⟩ : ∃ above', (match b.drop (b.length - i) with
          | [] => (above + β - s.2) % β
          | y :: _ => ((above + β - s.2) % β + β - x * y % β) % β) = above' ∧ above' < β
          ∧ ∃ c : Int, (above' : Int) = above - s.2 - x * value β (b.drop (b.length - i)) + β * c := by
        obtain ⟨c1, e1⟩ := sub_mod (n := β) (a := above) (b := s.2) (by omega)
        have lt1 := Nat.mod_lt (above + β - s.2) hβ
        generalize (above + β - s.2) % β = a1 at *
        cases b.drop (b.length - i) with
        | nil => exact ⟨a1, rfl, lt1, c1, by simp [value]; omega⟩
        | cons y ys =>
          have ly := Nat.mod_lt (x * y) hβ
          have dy := Nat.div_add_mod (x * y) β
          obtain ⟨c2, e2⟩ := sub_mod (n := β) (a := a1) (b := x * y % β) (by omega)
          refine ⟨_, rfl, Nat.mod_lt _ hβ, c1 + c2 + (x * y / β : Nat) + x * value β ys, ?_⟩
          rw [e2, e1]
          have dy : (β * (x * y / β : Nat) + (x * y % β : Nat) : Int) = x * y := by exact_mod_cast dy
          simp only [value]
          push_cast at dy ⊢
          generalize ((x : Int) * y / β) = Q at *
          generalize ((x : Int) * y % β) = R at *
          have : R = x * y - β * Q := by omega
          rw [this]; grind
      rw [ab]
      obtain ⟨⟨c, e⟩, c3, c4, c5⟩ := ih (i + 1) (r := r.take i ++ s.1) (above := above') hq (Limbs.append.2 ⟨hr.take i, m⟩) (by simp [l3, l]; omega) c2
      generalize leaveRows β b (i + 1) q (r.take i ++ s.1) above' = more at *
      refine ⟨?_, c3, c4, c5⟩
      obtain ⟨c', e'⟩ := e2
      have vr : (value β (r.take i ++ s.1) : Int) = value β (r.take i) + β ^ i * value β s.1 := by
        rw [value_append, l3]; push_cast; rfl
      have v' : (value β s.1 + value β (b.take (b.length - i)) * x : Int) = value β (r.drop i) + β ^ (b.length - i) * s.2 := by exact_mod_cast v
      have rcut' : (value β r : Int) = value β (r.take i) + β ^ i * value β (r.drop i) := by rw [rcut]; push_cast; rfl
      have bcut' : (value β b : Int) = value β (b.take (b.length - i)) + β ^ (b.length - i) * value β (b.drop (b.length - i)) := by
        conv => lhs; rw [bcut]
        push_cast; rfl
      refine ⟨c + c', ?_⟩
      rw [e, vr, e', rcut', pow1, pow]
      have vs : (value β s.1 : Int) = value β (r.drop i) + β ^ (b.length - i) * s.2 - value β (b.take (b.length - i)) * x := by omega
      rw [vs]
      simp only [value]
      push_cast
      rw [Int.pow_succ]
      have k : (β : Int) ^ i * x * value β b = β ^ i * x * value β (b.take (b.length - i)) + β ^ i * β ^ (b.length - i) * x * value β (b.drop (b.length - i)) := by
        rw [bcut']; grind
      generalize (value β b : Int) = B at *
      grind

/-- **`leave` gives the remainder, and puts the quotient right,** from one that may be one too large; whether by rows or by a product. -/
theorem leave_right {β few : Nat} (hβ : 1 < β) {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul) {a b q : List Nat} (ha : Limbs β a)
    (hb : Limbs β b) (hq : Limbs β q) (h : b.length ≤ a.length) (b0 : 0 < value β b) (hk : b.length < b.length + q.length)
    (one : value β q = value β a / value β b ∨ value β q = value β a / value β b + 1) :
    let r := leave β few mul a b q
    value β r.1 = value β a % value β b ∧ value β r.2 = value β a / value β b ∧ r.1.length = b.length ∧ r.2.length = q.length ∧ Limbs β r.1
      ∧ Limbs β r.2 := by
  have lt : (a.take b.length).length = b.length := by simp; omega
  have acut := value_take_drop (β := β) a b.length
  rw [lt] at acut
  have rest : ∃ y, value β (a.drop b.length) = a.getD b.length 0 + β * y := by
    by_cases g : b.length < a.length
    · rw [List.drop_eq_getElem_cons g]
      exact ⟨value β (a.drop (b.length + 1)), by simp [value, List.getD, List.getElem?_eq_getElem g]⟩
    · rw [List.drop_eq_nil_of_le (by omega), List.getD, List.getElem?_eq_none (by omega)]
      exact ⟨0, by simp [value]⟩
  obtain ⟨y, hy⟩ := rest
  have habove := getD_lt ha (by omega) b.length
  -- what both ways leave: the number less the product, but for a multiple of one above the limb above
  obtain ⟨s, es, ⟨c, hc⟩, l, m, u⟩ : ∃ s, (if q.length < few then leaveRows β b 0 q (a.take b.length) (a.getD b.length 0)
      else (((difference β (a.take b.length) ((mul q b).take b.length)).1,
        ((a.getD b.length 0 + β - (mul q b).getD b.length 0) % β + β - (difference β (a.take b.length) ((mul q b).take b.length)).2.toNat) % β) : List Nat × Nat)) = s
      ∧ (∃ c : Int, (value β s.1 + β ^ b.length * s.2 : Int) = value β a - value β q * value β b + β ^ (b.length + 1) * c)
      ∧ s.1.length = b.length ∧ Limbs β s.1 ∧ s.2 < β := by
    have pow1 : (β : Int) ^ (b.length + 1) = β ^ b.length * β := Int.pow_succ _ _
    have acut' : (value β a : Int) = value β (a.take b.length) + β ^ b.length * (a.getD b.length 0 + β * y) := by rw [acut, hy]; push_cast; rfl
    split
    · obtain ⟨⟨c, e⟩, c1, c2, c3⟩ := leaveRows_right hb 0 hq (ha.take b.length) lt habove
      refine ⟨_, rfl, ⟨c - y, ?_⟩, c1, c2, c3⟩
      rw [e, acut', pow1]; simp only [Int.pow_zero, Int.one_mul]; grind
    · obtain ⟨m1, m2, m3⟩ := hm q b hq hb
      generalize mul q b = t at *
      have l1 : (t.take b.length).length = b.length := by simp; omega
      obtain ⟨d1, d2, d3⟩ := difference_right hβ (show (t.take b.length).length ≤ (a.take b.length).length by omega) (ha.take _) (m3.take b.length)
      have tcut := value_take_drop (β := β) t b.length
      rw [l1] at tcut
      have htop := getD_lt m3 (show 0 < β by omega) b.length
      have trest : value β (t.drop b.length) = t.getD b.length 0 + β * value β (t.drop (b.length + 1)) := by
        rw [List.drop_eq_getElem_cons (show b.length < t.length by omega)]
        simp [value, List.getD, List.getElem?_eq_getElem (show b.length < t.length by omega)]
      generalize difference β (a.take b.length) (t.take b.length) = x at *
      obtain ⟨c1, e1⟩ := sub_mod (n := β) (a := a.getD b.length 0) (b := t.getD b.length 0) (by omega)
      have lt1 := Nat.mod_lt (a.getD b.length 0 + β - t.getD b.length 0) (show 0 < β by omega)
      generalize (a.getD b.length 0 + β - t.getD b.length 0) % β = a1 at *
      obtain ⟨c2, e2⟩ := sub_mod (n := β) (a := a1) (b := x.2.toNat) (by have := x.2.toNat_le; omega)
      refine ⟨_, rfl, ⟨c1 + c2 + value β (t.drop (b.length + 1)) - y, ?_⟩, d2.trans lt, d3, Nat.mod_lt _ (by omega)⟩
      rw [lt] at d1
      have d1' : (value β x.1 + value β (t.take b.length) : Int) = value β (a.take b.length) + β ^ b.length * x.2.toNat := by exact_mod_cast d1
      have m1' : (value β q * value β b : Int) = value β (t.take b.length) + β ^ b.length * (t.getD b.length 0 + β * value β (t.drop (b.length + 1))) := by
        have : value β q * value β b = value β (t.take b.length) + β ^ b.length * (t.getD b.length 0 + β * value β (t.drop (b.length + 1))) := by
          rw [← trest, ← tcut, m1]
        exact_mod_cast this
      simp only
      rw [e2, e1, acut', m1', pow1]
      have vx : (value β x.1 : Int) = value β (a.take b.length) + β ^ b.length * x.2.toNat - value β (t.take b.length) := by omega
      rw [vx]; grind
  simp only [leave]
  rw [es]
  have e := Nat.div_add_mod' (value β a) (value β b)
  have nb := Nat.mod_lt (value β a) b0
  have vb := value_lt hb
  have vs := value_lt m
  rw [l] at vs
  generalize hN : β ^ b.length = N at *
  have pow1 : (β : Int) ^ (b.length + 1) = N * β := by rw [Int.pow_succ, ← hN]; push_cast; rfl
  have pow0 : (β : Int) ^ b.length = N := by rw [← hN]; push_cast; rfl
  rw [pow1, pow0] at hc
  have N0 : 0 < N := by omega
  have total : value β s.1 + N * s.2 < N * β := by
    have := Nat.mul_le_mul_left N u
    rw [Nat.mul_succ] at this; omega
  have total' : (value β s.1 + N * s.2 : Int) < N * β := by exact_mod_cast total
  have total0 : (0 : Int) ≤ value β s.1 + N * s.2 := by exact_mod_cast Nat.zero_le _
  have hNβ : (N : Int) ≤ N * β := by exact_mod_cast Nat.le_mul_of_pos_right N (show 0 < β by omega)
  have key : (value β a : Int) = value β a / value β b * value β b + value β a % value β b := by exact_mod_cast e.symm
  have eQ : ((value β a / value β b : Nat) : Int) = (value β a : Int) / value β b := by push_cast; rfl
  have eR : ((value β a % value β b : Nat) : Int) = (value β a : Int) % value β b := by push_cast; rfl
  rw [← eQ, ← eR] at key
  generalize value β a / value β b = Q at *
  generalize value β a % value β b = R at *
  rcases one with one | one
  · -- the quotient
    have x : (value β s.1 + N * s.2 : Int) = R + N * β * c := by rw [hc, key, one]; omega
    have c0 : c = 0 := by
      have h1 : c < 1 := by
        apply Int.lt_of_mul_lt_mul_left (a := (N * β : Int)) _ (by omega); omega
      have h2 : -1 < c := by
        apply Int.lt_of_mul_lt_mul_left (a := (N * β : Int)) _ (by omega); omega
      omega
    subst c0
    have x : value β s.1 + N * s.2 = R := by
      have : (value β s.1 + N * s.2 : Int) = R := by omega
      exact_mod_cast this
    have z : s.2 = 0 := by
      apply Nat.eq_zero_of_not_pos; intro p
      have := Nat.le_mul_of_pos_right N p
      omega
    simp only [z, ne_eq, not_true_eq_false, ite_false]
    rw [z, Nat.mul_zero, Nat.add_zero] at x
    exact ⟨x, one, l, trivial, m, hq⟩
  · -- one more
    have x : (value β s.1 + N * s.2 : Int) = R - value β b + N * β * c := by
      rw [hc, key, one]; push_cast; grind
    have c1 : c = 1 := by
      have h1 : c < 2 := by
        apply Int.lt_of_mul_lt_mul_left (a := (N * β : Int)) _ (by omega); omega
      have h2 : 0 < c := by
        apply Int.lt_of_mul_lt_mul_left (a := (N * β : Int)) _ (by omega); omega
      omega
    subst c1
    have x : value β s.1 + N * s.2 + value β b = R + N * β := by
      have : (value β s.1 + N * s.2 + value β b : Int) = R + N * β := by omega
      exact_mod_cast this
    have two : N * 2 ≤ N * β := Nat.mul_le_mul_left _ hβ
    have z : s.2 + 1 = β := by
      apply Nat.le_antisymm u
      apply Nat.le_of_not_lt; intro g
      have := Nat.mul_le_mul_left N g
      rw [Nat.mul_succ, Nat.mul_succ] at this; omega
    have nz : s.2 ≠ 0 := by omega
    simp only [nz, ne_eq, not_false_eq_true, ite_true]
    obtain ⟨y1, y2, y3⟩ := sum_right hβ (show b.length ≤ s.1.length by omega) m hb
    have vy := value_lt y3
    rw [y2] at vy
    rw [l, hN] at y1 vy
    have x' : value β s.1 + value β b = R + N := by
      have : N * β = N * s.2 + N := by rw [← z, Nat.mul_succ]
      omega
    have q0 : q ≠ [] := by intro n; rw [n] at one; simp [value] at one
    have l1 : [1].length ≤ q.length := List.length_pos_iff.2 q0
    have m1 : Limbs β [1] := Limbs.cons.2 ⟨hβ, .nil⟩
    obtain ⟨z1, z2, z3⟩ := difference_right hβ l1 hq m1
    have zb := difference_borrow hβ l1 hq m1
    have v1 : value β [1] = 1 := by simp [value]
    rw [v1] at z1 zb
    have nb : (difference β q [1]).2 = false := by
      cases c : (difference β q [1]).2
      · rfl
      · have := zb.1 c; omega
    rw [nb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at z1
    refine ⟨?_, by omega, y2.trans l, z2, y3, z3⟩
    cases c : (sum β s.1 b).2
    · rw [c, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at y1; omega
    · rw [c, Bool.toNat_true, Nat.mul_one] at y1; omega

/-! ## Any two numbers -/

/-- `divide`: a number by a divisor with the top bit set, of any length. The quotient may have a 1 above as many limbs as the number has more. -/
def divideInPlace (w : Nat) (f : List Nat → List Nat → List Nat × List Nat) (u d : List Nat) : (List Nat × List Nat) × Bool :=
  let k := u.length - d.length
  let above := (cmpMag (u.drop k) d).isGE
  let u := if above then u.take k ++ (difference (2 ^ w) (u.drop k) d).1 else u
  (match d with
    | [d0] => let k := digits u [d0]; let r := byLimb w (if k < 8 then 0 else k / 2) u k d0; ([r.2], r.1)
    | _ => f u d, above)

/-- A number whose highest limb is below the divisor's has as many limbs more as the quotient. -/
theorem digits_below {β : Nat} {u : List Nat} {d0 : Nat} (hu : Limbs β u) (h : 1 ≤ u.length) (lt : value β u < β ^ (u.length - 1) * d0) :
    digits u [d0] = u.length - 1 := by
  rcases List.eq_nil_or_concat u with rfl | ⟨us, x, rfl⟩
  · simp at h
  · rw [List.concat_eq_append] at *
    have x0 : x < d0 := by
      apply Nat.lt_of_mul_lt_mul_left (a := β ^ us.length)
      rw [value_append] at lt
      simp only [value, Nat.mul_zero, Nat.add_zero, List.length_append, List.length_singleton, Nat.add_sub_cancel] at lt
      omega
    simp [digits, Nat.not_le.2 x0]

/-- **`divide` divides.** -/
theorem divideInPlace_right {w : Nat} (hw : 0 < w) {f : List Nat → List Nat → List Nat × List Nat} (hf : Right (2 ^ w) f) {u d : List Nat} (hu : Limbs (2 ^ w) u)
    (hd : Limbs (2 ^ w) d) (h1 : 1 ≤ d.length) (h : d.length ≤ u.length) (large : (2 ^ w) ^ d.length ≤ 2 * value (2 ^ w) d) :
    let r := divideInPlace w f u d
    value (2 ^ w) u = (value (2 ^ w) r.1.2 + (2 ^ w) ^ (u.length - d.length) * r.2.toNat) * value (2 ^ w) d + value (2 ^ w) r.1.1
      ∧ value (2 ^ w) r.1.1 < value (2 ^ w) d ∧ r.1.1.length = d.length ∧ r.1.2.length = u.length - d.length ∧ Limbs (2 ^ w) r.1.1
      ∧ Limbs (2 ^ w) r.1.2 := by
  have hβ : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [divideInPlace]
  obtain ⟨k, hk⟩ : ∃ k, u.length - d.length = k := ⟨_, rfl⟩
  rw [hk]
  have posn : 0 < (2 ^ w) ^ d.length := Nat.pow_pos (by omega)
  have posk : 0 < (2 ^ w) ^ k := Nat.pow_pos (by omega)
  have lh : (u.drop k).length = d.length := by simp; omega
  have lk : (u.take k).length = k := by simp; omega
  have cut := value_take_drop (β := 2 ^ w) u k
  rw [lk] at cut
  have vk := value_lt (hu.take k)
  rw [lk] at vk
  have vh := value_lt (hu.drop k)
  rw [lh] at vh
  rw [cmpMag_same lh (hu.drop k) hd]
  -- the number, without one of the divisor in the highest place, if it's there
  obtain ⟨u', eu, vu, lu, mu, small⟩ : ∃ u', (if (compare (value (2 ^ w) (u.drop k)) (value (2 ^ w) d)).isGE = true then
        u.take k ++ (difference (2 ^ w) (u.drop k) d).1 else u) = u'
      ∧ value (2 ^ w) u = value (2 ^ w) u' + (2 ^ w) ^ k * (compare (value (2 ^ w) (u.drop k)) (value (2 ^ w) d)).isGE.toNat * value (2 ^ w) d
      ∧ u'.length = u.length ∧ Limbs (2 ^ w) u' ∧ value (2 ^ w) u' < (2 ^ w) ^ k * value (2 ^ w) d := by
    by_cases g : value (2 ^ w) d ≤ value (2 ^ w) (u.drop k)
    · have c : (compare (value (2 ^ w) (u.drop k)) (value (2 ^ w) d)).isGE = true := by simp [Nat.isGE_compare, g]
      obtain ⟨v, l, m⟩ := difference_right hβ (by omega) (hu.drop k) hd
      have b := difference_borrow hβ (show d.length ≤ (u.drop k).length by omega) (hu.drop k) hd
      have nb : (difference (2 ^ w) (u.drop k) d).2 = false := by
        cases c : (difference (2 ^ w) (u.drop k) d).2
        · rfl
        · have := b.1 c; omega
      rw [nb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
      have e : value (2 ^ w) (u.take k ++ (difference (2 ^ w) (u.drop k) d).1)
          = value (2 ^ w) (u.take k) + (2 ^ w) ^ k * value (2 ^ w) (difference (2 ^ w) (u.drop k) d).1 := by rw [value_append, lk]
      refine ⟨_, by simp only [c, ite_true], ?_, by simp [l, lk]; omega, Limbs.append.2 ⟨hu.take k, m⟩, ?_⟩
      · rw [e, c, cut, ← v]; simp only [Bool.toNat_true, Nat.mul_one]; grind
      · rw [e]
        have := Nat.mul_le_mul_left ((2 ^ w) ^ k) (show value (2 ^ w) (difference (2 ^ w) (u.drop k) d).1 + 1 ≤ value (2 ^ w) d by omega)
        rw [Nat.mul_succ] at this; omega
    · have c : (compare (value (2 ^ w) (u.drop k)) (value (2 ^ w) d)).isGE = false := by rw [Nat.compare_eq_lt.2 (Nat.lt_of_not_le g)]; rfl
      refine ⟨u, by simp only [c, Bool.false_eq_true, ite_false], by rw [c]; simp, rfl, hu, ?_⟩
      have := Nat.mul_le_mul_left ((2 ^ w) ^ k) (Nat.lt_of_not_le g)
      rw [Nat.mul_succ] at this; omega
  rw [eu]
  have D0 : 0 < value (2 ^ w) d := by omega
  have e := Nat.div_add_mod' (value (2 ^ w) u') (value (2 ^ w) d)
  have nD := Nat.mod_lt (value (2 ^ w) u') D0
  generalize (compare (value (2 ^ w) (u.drop k)) (value (2 ^ w) d)).isGE = above at *
  have finish {r : List Nat × List Nat} (q : value (2 ^ w) r.2 = value (2 ^ w) u' / value (2 ^ w) d) (m : value (2 ^ w) r.1 = value (2 ^ w) u' % value (2 ^ w) d) :
      value (2 ^ w) u = (value (2 ^ w) r.2 + (2 ^ w) ^ k * above.toNat) * value (2 ^ w) d + value (2 ^ w) r.1 ∧ value (2 ^ w) r.1 < value (2 ^ w) d := by
    rw [q, m, vu, Nat.add_mul]
    exact ⟨by omega, nD⟩
  split
  · -- by one limb
    rename_i d0
    obtain ⟨lt, _⟩ := Limbs.cons.1 hd
    have v0 : value (2 ^ w) [d0] = d0 := by simp [value]
    rw [v0] at D0 small
    simp only [List.length_singleton] at hk h
    have ek : digits u' [d0] = k := by rw [digits_below mu (by omega) (by rw [lu, hk]; exact small)]; omega
    rw [ek]
    obtain ⟨q, m, l, n⟩ := byLimb_right (if k < 8 then 0 else k / 2) mu D0 lt (k := k) (by omega) (by rw [Nat.mul_comm]; exact small)
    obtain ⟨x, y⟩ := finish (r := ([(byLimb w (if k < 8 then 0 else k / 2) u' k d0).2], (byLimb w (if k < 8 then 0 else k / 2) u' k d0).1))
      (by rw [v0]; exact q) (by rw [v0, ← m]; simp [value])
    refine ⟨x, y, rfl, l, Limbs.cons.2 ⟨?_, .nil⟩, n⟩
    rw [m]; exact Nat.lt_trans (Nat.mod_lt _ D0) lt
  · -- by more
    rename_i h2
    have long : 2 ≤ d.length := by
      match d, h1, h2 with
      | [d0], _, h2 => exact absurd rfl (h2 d0)
      | _ :: _ :: _, _, _ => simp
    have hd' : Shifted (2 ^ w) d := ⟨hd, long, top_of_large (h := 2 ^ (w - 1)) (by rw [← Nat.pow_succ']; congr 1; omega) hd h1 large⟩
    obtain ⟨q, m, l1, l2, m1, m2⟩ := hf u' d hd' mu (by omega) (by rw [lu, hk]; exact small)
    obtain ⟨x, y⟩ := finish (r := f u' d) q m
    exact ⟨x, y, l1, by omega, m1, m2⟩

/-- What's chosen by the lengths alone, and can be chosen as one likes: from how many limbs of the quotient on it's found by halves (`cuts`), up to how many
its product is taken by rows (`few`), and for which lengths the remainder is what a quotient found from the highest limbs leaves (`short`). -/
structure Ways where
  cuts : Nat
  few : Nat
  short : Nat → Nat → Bool

/-- `both`: what's left, and the quotient, by a divisor of two limbs or more. -/
def both (w : Nat) (ways : Ways) (f g : List Nat → List Nat → List Nat × List Nat) (mul : List Nat → List Nat → List Nat) (a b : List Nat) :
    List Nat × List Nat :=
  let k := digits a b
  if ways.short b.length k then leave (2 ^ w) ways.few mul a b (estimate w g a b).1
  else
    let s := leading w (b.getD (b.length - 1) 0)
    let r := (divideInPlace w f (shiftedFrom w s a 0 (b.length + k)) (divisorFrom w s b 0)).1
    (shr w s r.1, r.2)

/-- The quotient alone, as `div_mag_into` finds it: what it leaves is asked for only where it isn't sure. -/
def quotient (w : Nat) (ways : Ways) (g : List Nat → List Nat → List Nat × List Nat) (mul : List Nat → List Nat → List Nat) (a b : List Nat) : List Nat :=
  let q := estimate w g a b
  if q.2 then q.1 else (leave (2 ^ w) ways.few mul a b q.1).2

/-- What's asked of two numbers here: a divisor of two limbs or more without zeros above, and a quotient with a limb at least, which memory holds. -/
structure Long (w : Nat) (a b : List Nat) : Prop where
  number : Limbs (2 ^ w) a
  divisor : Limbs (2 ^ w) b
  normal : Normal b
  two : 2 ≤ b.length
  some : 0 < digits a b
  room : 2 * digits a b < 2 ^ w

theorem quotient_right {w : Nat} (hw : 0 < w) {ways : Ways} {g : List Nat → List Nat → List Nat × List Nat} (hg : FindsAll (2 ^ w) g)
    {mul : List Nat → List Nat → List Nat} (hm : Multiplies (2 ^ w) mul) {a b : List Nat} (h : Long w a b) :
    value (2 ^ w) (quotient w ways g mul a b) = value (2 ^ w) a / value (2 ^ w) b := by
  have b0 : b ≠ [] := by intro z; have := h.two; rw [z] at this; simp at this
  have hk := h.some
  have two2 := h.two
  have len := (digits_right h.number h.divisor h.normal b0).2
  obtain ⟨one, sure, l, m⟩ := estimate_right hw hg h.number h.divisor h.normal h.two h.some h.room
  simp only [quotient]
  split
  · rename_i g; exact sure g
  · exact (leave_right (Nat.one_lt_two_pow (by omega)) hm h.number h.divisor m (by omega) (shifted_divisor h.divisor h.normal (by omega)).2.2.2 (by omega) one).2.1

theorem both_right {w : Nat} (hw : 0 < w) {ways : Ways} {f g : List Nat → List Nat → List Nat × List Nat} (hf : Right (2 ^ w) f)
    (hg : FindsAll (2 ^ w) g) {mul : List Nat → List Nat → List Nat} (hm : Multiplies (2 ^ w) mul) {a b : List Nat} (h : Long w a b) :
    let r := both w ways f g mul a b
    value (2 ^ w) r.1 = value (2 ^ w) a % value (2 ^ w) b ∧ value (2 ^ w) r.2 = value (2 ^ w) a / value (2 ^ w) b := by
  have b0 : b ≠ [] := by intro z; have := h.two; rw [z] at this; simp at this
  have hk := h.some
  have two2 := h.two
  obtain ⟨lt, len⟩ := digits_right h.number h.divisor h.normal b0
  obtain ⟨hs, small, large, v0⟩ := shifted_divisor h.divisor h.normal (by omega)
  simp only [both]
  split
  · obtain ⟨one, sure, l, m⟩ := estimate_right hw hg h.number h.divisor h.normal h.two h.some h.room
    have r := leave_right (few := ways.few) (Nat.one_lt_two_pow (by omega)) hm h.number h.divisor m (by omega) v0 (by omega) one
    exact ⟨r.1, r.2.1⟩
  · generalize digits a b = k at *
    generalize leading w (b.getD (b.length - 1) 0) = s at *
    have pos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
    have ltA : value (2 ^ w) a * 2 ^ s < (2 ^ w) ^ k * (value (2 ^ w) b * 2 ^ s) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((2 ^ w) ^ k)]; exact Nat.mul_lt_mul_of_pos_right lt pos
    obtain ⟨vd, ld, md⟩ := divisorFrom_right hs h.divisor (p := 0) (Nat.zero_le _) small
    rw [Nat.sub_zero] at ld
    obtain ⟨vu, lu, mu⟩ := shiftedFrom_right hs h.number (p := 0) (n := b.length + k) (by omega) (by
      have := Nat.mul_le_mul_left ((2 ^ w) ^ k) (Nat.le_of_lt small)
      rw [← Nat.pow_add, show k + b.length = 0 + (b.length + k) by omega] at this
      omega)
    rw [Nat.pow_zero, Nat.div_one] at vd vu
    generalize divisorFrom w s b 0 = d at *
    generalize shiftedFrom w s a 0 (b.length + k) = u at *
    obtain ⟨e, r, l1, l2, m1, m2⟩ := divideInPlace_right hw hf mu md (by omega) (by omega) (by rw [ld, vd]; exact large)
    generalize divideInPlace w f u d = x at *
    rw [lu, ld, Nat.add_sub_cancel_left] at e
    rw [vu, vd] at e
    rw [vd] at r
    have above : x.2 = false := by
      cases c : x.2
      · rfl
      · rw [c, Bool.toNat_true, Nat.mul_one, Nat.add_mul] at e; omega
    rw [above, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at e
    obtain ⟨o, o'⟩ := only e r
    rw [Nat.mul_div_mul_right _ _ pos] at o
    rw [Nat.mul_mod_mul_right] at o'
    refine ⟨?_, o.symm⟩
    simp only
    rw [(shr_right hs m1).1, ← o', Nat.mul_div_cancel _ pos]

/-- **Quotients and remainders of any two numbers are Lean's,** as `div_mag_into`, `rem_mag_into`, `divrem_mag_into` and `divrem_mag` find them, whatever the
lengths are at which another way begins, for right products, and where very long numbers take another way (`far`, `farAlone`), if that's right. (`apart` says
whether the quotient is asked for alone, and `one` finds a remainder by one limb.) -/
theorem quotients_and_remainders {w : Nat} (hw : 0 < w) {one : List Nat → Nat → Nat} (ho : LeavesByOne w one) {ways : Ways} (hc : 2 ≤ ways.cuts)
    (rows long alone : Nat → Nat → Bool)
    {far farAlone : List Nat → List Nat → List Nat × List Nat} (hfar : RightFor (2 ^ w) long far)
    (hfarAlone : ∀ u d, alone d.length (u.length - d.length) = true → Shifted (2 ^ w) d → Limbs (2 ^ w) u → d.length ≤ u.length →
      Finds (2 ^ w) u d (farAlone u d))
    (depth : Nat) {mul : List Nat → List Nat → List Nat} (hm : Multiplies (2 ^ w) mul) (apart : Bool) {a b : List Nat} (ha : Limbs (2 ^ w) a)
    (hb : Limbs (2 ^ w) b) (nb : Normal b) (b0 : b ≠ []) (room : 2 * digits a b < 2 ^ w) :
    let f := fun u d => divideBy (2 ^ w) rows long far mul (inverse (2 ^ w) d) depth u d
    let g := fun u d => quotientBy (2 ^ w) ways.cuts alone farAlone f u d (inverse (2 ^ w) d)
    let byWays := fun a b => (if apart then quotient w ways g mul a b else (both w ways f g mul a b).2, (both w ways f g mul a b).1)
    value (2 ^ w) (divMag w one byWays a b).1 = value (2 ^ w) a / value (2 ^ w) b
      ∧ value (2 ^ w) (divMag w one byWays a b).2 = value (2 ^ w) a % value (2 ^ w) b := by
  have hf : Right (2 ^ w) fun u d => divideBy (2 ^ w) rows long far mul (inverse (2 ^ w) d) depth u d :=
    fun u d hd hu h lt => divideBy_right rows long hfar hm depth hd hu h lt
  have hg : FindsAll (2 ^ w) fun u d => quotientBy (2 ^ w) ways.cuts alone farAlone (fun u d => divideBy (2 ^ w) rows long far mul (inverse (2 ^ w) d) depth u d)
      u d (inverse (2 ^ w) d) :=
    fun u d hd hu h => quotientBy_right hc hf hd hu h (hfarAlone u d · hd hu h)
  refine divMag_right ho ha hb nb b0 fun h2 hk => ?_
  have h : Long w a b := ⟨ha, hb, nb, by omega, hk, room⟩
  have both := both_right (ways := ways) hw hf hg hm h
  refine ⟨?_, both.1⟩
  cases apart
  · exact both.2
  · exact quotient_right (ways := ways) hw hg hm h

end BigNumbers

import BigNumbers.ByOne
import BigNumbers.Sums

/-!
# Products by Schönhage and Strassen's transform

The numbers modulo `β^n + 1` that `mag/fft.rs` computes with, `n + 1` limbs no more than `β^n` (`Residue`), and its steps on them: what's above `β^n`
taken away (`settle_right`), a number less (`negateF_right`), sums, differences and products by a power of 2 (`addF_right`, `subF_right`,
`shiftF_right`), for every limb that there is.
-/

namespace BigNumbers

/-- A number modulo `β^n + 1`, as `fft.rs` keeps one: `n + 1` limbs, and no more than `β^n`. -/
structure Residue (β n : Nat) (x : List Nat) : Prop where
  length : x.length = n + 1
  limbs : Limbs β x
  most : value β x ≤ β ^ n

/-- `a ≡ b` modulo `m`, as integers. -/
def Same (m : Nat) (a b : Int) : Prop := ∃ c : Int, a = b + m * c

theorem Same.refl (m : Nat) (a : Int) : Same m a a := ⟨0, by simp⟩

theorem Same.symm {m : Nat} {a b : Int} (h : Same m a b) : Same m b a := by
  obtain ⟨c, e⟩ := h; exact ⟨-c, by rw [e]; grind⟩

theorem Same.trans {m : Nat} {a b c : Int} (h : Same m a b) (g : Same m b c) : Same m a c := by
  obtain ⟨x, e⟩ := h; obtain ⟨y, f⟩ := g; exact ⟨x + y, by rw [e, f]; grind⟩

theorem Same.add {m : Nat} {a b c d : Int} (h : Same m a b) (g : Same m c d) : Same m (a + c) (b + d) := by
  obtain ⟨x, e⟩ := h; obtain ⟨y, f⟩ := g; exact ⟨x + y, by rw [e, f]; grind⟩

theorem Same.sub {m : Nat} {a b c d : Int} (h : Same m a b) (g : Same m c d) : Same m (a - c) (b - d) := by
  obtain ⟨x, e⟩ := h; obtain ⟨y, f⟩ := g; exact ⟨x - y, by rw [e, f]; grind⟩

theorem Same.mul {m : Nat} {a b c d : Int} (h : Same m a b) (g : Same m c d) : Same m (a * c) (b * d) := by
  obtain ⟨x, e⟩ := h; obtain ⟨y, f⟩ := g; exact ⟨x * d + b * y + m * x * y, by rw [e, f]; grind⟩

theorem Same.mul_left {m : Nat} (k : Int) {a b : Int} (h : Same m a b) : Same m (k * a) (k * b) := (Same.refl m k).mul h

theorem Same.neg {m : Nat} {a b : Int} (h : Same m a b) : Same m (-a) (-b) := by
  obtain ⟨x, e⟩ := h; exact ⟨-x, by rw [e]; grind⟩

theorem Same.pow {m : Nat} {a b : Int} (h : Same m a b) (n : Nat) : Same m (a ^ n) (b ^ n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih => rw [Int.pow_succ, Int.pow_succ]; exact ih.mul h

/-- Two numbers from 0 to `m − 1`, or to `m` where one is … that are the same modulo `m` are the same. -/
theorem Same.eq {m : Nat} {a b : Nat} (h : Same m a b) (ha : a < m) (hb : b < m) : a = b := by
  obtain ⟨c, e⟩ := h
  rcases Int.lt_trichotomy c 0 with g | g | g
  · have : (m : Int) * c ≤ -m := by have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : Int) ≤ m by omega); omega
    omega
  · subst g; omega
  · have : (m : Int) ≤ m * c := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0 : Int) ≤ m by omega); omega
    omega

/-- `β^n` is −1 modulo `β^n + 1`. -/
theorem power_is_minus_one (β n : Nat) : Same (β ^ n + 1) (β ^ n : Nat) (-1) := ⟨1, by push_cast; omega⟩

/-! ## What's above `β^n`, taken away -/

/-- `settle_past`: `lo − top` modulo `β^n + 1`, for the `n` limbs `lo`. -/
def settlePast (β : Nat) (lo : List Nat) (top : Int) : List Nat :=
  if 0 < top then
    let d := difference β lo [top.toNat]
    if d.2 then let s := sum β d.1 [1]; s.1 ++ [s.2.toNat] else d.1 ++ [0]
  else
    let s := sum β lo [top.natAbs]
    if s.2 then
      let d := difference β s.1 [1]
      if d.2 then List.replicate lo.length 0 ++ [1] else d.1 ++ [0]
    else s.1 ++ [0]

/-- `settle`: the same, where the lowest limb takes all of `top` by that limb alone. -/
def settle (β : Nat) (lo : List Nat) (top : Int) : List Nat :=
  let x : Int := (lo.headD 0 : Nat) - top
  if 0 ≤ x ∧ x < β then x.toNat :: lo.tail ++ [0] else settlePast β lo top

theorem one_limb {β : Nat} {x : Nat} (h : x < β) : Limbs β [x] ∧ value β [x] = x := ⟨Limbs.cons.2 ⟨h, .nil⟩, by simp [value]⟩

theorem value_snoc {β : Nat} (xs : List Nat) (c : Nat) : value β (xs ++ [c]) = value β xs + β ^ xs.length * c := by
  rw [value_append]; simp [value]

theorem settlePast_right {β : Nat} (hβ : 1 < β) {lo : List Nat} (hl : Limbs β lo) (n0 : 0 < lo.length) {top : Int} (ht : top.natAbs < β) :
    Residue β lo.length (settlePast β lo top) ∧ Same (β ^ lo.length + 1) (value β (settlePast β lo top)) (value β lo - top) := by
  have hn : β ≤ β ^ lo.length := by
    have := Nat.pow_le_pow_right (show 0 < β by omega) n0; simpa using this
  have vl := value_lt hl
  simp only [settlePast]
  split
  · rename_i pos
    obtain ⟨l1, v1⟩ := one_limb (β := β) (x := top.toNat) (by omega)
    obtain ⟨dv, dl, dm⟩ := difference_right hβ (show [top.toNat].length ≤ lo.length by simp; omega) hl l1
    rw [v1] at dv
    generalize difference β lo [top.toNat] = d at *
    split
    · rename_i borrow
      rw [borrow, Bool.toNat_true, Nat.mul_one] at dv
      obtain ⟨o1, w1⟩ := one_limb (β := β) (x := 1) hβ
      obtain ⟨sv, sl, sm⟩ := sum_right hβ (show [1].length ≤ d.1.length by simp; omega) dm o1
      rw [w1, dl] at sv
      generalize sum β d.1 [1] = s at *
      have vd := value_lt dm
      rw [dl] at vd
      have r := value_snoc (β := β) s.1 s.2.toNat
      rw [sl, dl] at r
      refine ⟨⟨by simp [sl, dl], Limbs.append.2 ⟨sm, Limbs.cons.2 ⟨by cases s.2 <;> simp <;> omega, .nil⟩⟩, ?_⟩, ⟨1, ?_⟩⟩ <;> rw [r] <;>
        generalize β ^ lo.length = N at * <;> push_cast <;> omega
    · rename_i borrow
      simp only [Bool.not_eq_true] at borrow
      rw [borrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at dv
      have r := value_snoc (β := β) d.1 0
      rw [Nat.mul_zero, Nat.add_zero] at r
      refine ⟨⟨by simp [dl], Limbs.append.2 ⟨dm, Limbs.cons.2 ⟨by omega, .nil⟩⟩, ?_⟩, ⟨0, ?_⟩⟩ <;> rw [r] <;>
        generalize β ^ lo.length = N at * <;> push_cast <;> omega
  · rename_i neg
    obtain ⟨l1, v1⟩ := one_limb (β := β) (x := top.natAbs) ht
    obtain ⟨sv, sl, sm⟩ := sum_right hβ (show [top.natAbs].length ≤ lo.length by simp; omega) hl l1
    rw [v1] at sv
    generalize sum β lo [top.natAbs] = s at *
    have vs := value_lt sm
    rw [sl] at vs
    split
    · rename_i carry
      rw [carry, Bool.toNat_true, Nat.mul_one] at sv
      obtain ⟨o1, w1⟩ := one_limb (β := β) (x := 1) hβ
      obtain ⟨dv, dl, dm⟩ := difference_right hβ (show [1].length ≤ s.1.length by simp; omega) sm o1
      have nb := difference_borrow hβ (show [1].length ≤ s.1.length by simp; omega) sm o1
      rw [w1, sl] at dv
      rw [w1] at nb
      generalize difference β s.1 [1] = d at *
      split
      · rename_i borrow
        have z := nb.1 borrow
        have r : value β (List.replicate lo.length 0 ++ [1]) = β ^ lo.length := by
          rw [value_snoc, value_zeros, List.length_replicate]; simp
        refine ⟨⟨by simp, Limbs.append.2 ⟨.zeros (by omega) _, Limbs.cons.2 ⟨hβ, .nil⟩⟩, by rw [r]; exact Nat.le_refl _⟩, ⟨0, ?_⟩⟩
        have r' : (value β (List.replicate lo.length 0 ++ [1]) : Int) = ((β ^ lo.length : Nat) : Int) := by rw [r]
        rw [r']; generalize β ^ lo.length = N at *; push_cast; omega
      · rename_i borrow
        simp only [Bool.not_eq_true] at borrow
        rw [borrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at dv
        have r := value_snoc (β := β) d.1 0
        rw [Nat.mul_zero, Nat.add_zero] at r
        refine ⟨⟨by simp [dl, sl], Limbs.append.2 ⟨dm, Limbs.cons.2 ⟨by omega, .nil⟩⟩, ?_⟩, ⟨-1, ?_⟩⟩ <;> rw [r] <;>
          generalize β ^ lo.length = N at * <;> push_cast <;> omega
    · rename_i carry
      simp only [Bool.not_eq_true] at carry
      rw [carry, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at sv
      have r := value_snoc (β := β) s.1 0
      rw [Nat.mul_zero, Nat.add_zero] at r
      refine ⟨⟨by simp [sl], Limbs.append.2 ⟨sm, Limbs.cons.2 ⟨by omega, .nil⟩⟩, ?_⟩, ⟨0, ?_⟩⟩ <;> rw [r] <;>
        generalize β ^ lo.length = N at * <;> push_cast <;> omega

theorem settle_right {β : Nat} (hβ : 1 < β) {lo : List Nat} (hl : Limbs β lo) (n0 : 0 < lo.length) {top : Int} (ht : top.natAbs < β) :
    Residue β lo.length (settle β lo top) ∧ Same (β ^ lo.length + 1) (value β (settle β lo top)) (value β lo - top) := by
  simp only [settle]
  split
  · rename_i g
    cases lo with
    | nil => simp at n0
    | cons y ys =>
      obtain ⟨hy, hs⟩ := Limbs.cons.1 hl
      simp only [List.headD_cons, List.tail_cons] at g ⊢
      obtain ⟨x, hx⟩ : ∃ x : Nat, (y : Int) - top = x := ⟨((y : Int) - top).toNat, by omega⟩
      rw [hx, Int.toNat_natCast]
      have mx : Limbs β (x :: ys) := Limbs.cons.2 ⟨by omega, hs⟩
      have v := value_snoc (β := β) (x :: ys) 0
      rw [Nat.mul_zero, Nat.add_zero] at v
      have b := value_lt mx
      refine ⟨⟨by simp, Limbs.append.2 ⟨mx, Limbs.cons.2 ⟨by omega, .nil⟩⟩, ?_⟩, ⟨0, ?_⟩⟩
      · rw [v]; exact Nat.le_of_lt b
      · rw [v]; simp only [value]; push_cast; omega
  · exact settlePast_right hβ hl n0 ht

/-! ## A number less, sums and differences -/

theorem value_zero_mem {β : Nat} (hβ : 0 < β) {xs : List Nat} (h : value β xs = 0) {y : Nat} (hy : y ∈ xs) : y = 0 := by
  have _ := hβ
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    simp only [value] at h
    have hx : x = 0 := by omega
    have hs : value β xs = 0 := by
      apply Decidable.byContradiction; intro g
      have := Nat.mul_le_mul_left β (Nat.one_le_iff_ne_zero.2 g); rw [Nat.mul_one] at this; omega
    rcases List.mem_cons.1 hy with e | e
    · omega
    · exact ih hs e

theorem value_of_zeros {β : Nat} {xs : List Nat} (h : ∀ y ∈ xs, y = 0) : value β xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [value]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]; simp

/-- `negate`. -/
def negateF (β : Nat) (x : List Nat) : List Nat :=
  let n := x.length - 1
  if x.getD n 0 ≠ 0 then 1 :: List.replicate n 0
  else if x.any (· ≠ 0) then let s := sum β ((x.take n).map (β - 1 - ·)) [2]; s.1 ++ [s.2.toNat]
  else x

/-- The complement of each limb. -/
theorem value_complement {β : Nat} (hβ : 0 < β) {xs : List Nat} (h : Limbs β xs) :
    value β (xs.map (β - 1 - ·)) + value β xs + 1 = β ^ xs.length ∧ Limbs β (xs.map (β - 1 - ·)) := by
  have _ := hβ
  induction xs with
  | nil => simp [value, Limbs.nil]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := Limbs.cons.1 h
    obtain ⟨v, l⟩ := ih hs
    refine ⟨?_, Limbs.cons.2 ⟨show β - 1 - x < β by omega, l⟩⟩
    simp only [List.map_cons, value, List.length_cons, Nat.pow_succ']
    rw [← v]
    generalize value β (xs.map (β - 1 - ·)) = c at *
    obtain ⟨y, hy⟩ : ∃ y, β - 1 - x = y := ⟨_, rfl⟩
    rw [hy]
    have : β = x + y + 1 := by omega
    rw [this, Nat.add_mul, Nat.add_mul]; grind

/-- The limbs below the highest one of a residue, and it. -/
theorem Residue.split {β n : Nat} {x : List Nat} (h : Residue β n x) :
    value β x = value β (x.take n) + β ^ n * x.getD n 0 ∧ (x.take n).length = n ∧ Limbs β (x.take n) ∧ x.getD n 0 ≤ 1
      ∧ (x.getD n 0 = 1 → value β (x.take n) = 0) := by
  have cut := value_take_drop (β := β) x n
  have lt : (x.take n).length = n := by simp [h.length]
  rw [lt] at cut
  have d : x.drop n = [x.getD n 0] := by
    rw [List.drop_eq_getElem_cons (by rw [h.length]; omega), List.drop_eq_nil_of_le (by rw [h.length]; omega), List.getD, List.getElem?_eq_getElem (by rw [h.length]; omega)]
    simp
  rw [d] at cut
  simp only [value, Nat.mul_zero, Nat.add_zero] at cut
  have vl := value_lt (h.limbs.take n)
  rw [lt] at vl
  have most := h.most
  refine ⟨cut, lt, h.limbs.take n, ?_, ?_⟩
  · apply Decidable.byContradiction; intro g
    have : β ^ n * 2 ≤ β ^ n * x.getD n 0 := Nat.mul_le_mul_left _ (by omega)
    have : 0 < β ^ n := by
      apply Nat.pos_of_ne_zero; intro z; rw [z] at vl; omega
    omega
  · intro g; rw [g, Nat.mul_one] at cut; omega

theorem negateF_right {β n : Nat} (hβ : 2 < β) {x : List Nat} (h : Residue β n x) :
    Residue β n (negateF β x) ∧ Same (β ^ n + 1) (value β (negateF β x)) (-(value β x : Int)) := by
  obtain ⟨cut, lt, lm, top, zero⟩ := h.split
  have hl := h.length
  simp only [negateF, show x.length - 1 = n by omega]
  split
  · rename_i g
    have g1 : x.getD n 0 = 1 := by omega
    have z := zero g1
    rw [g1, Nat.mul_one, z, Nat.zero_add] at cut
    refine ⟨⟨by simp, Limbs.cons.2 ⟨by omega, .zeros (by omega) _⟩, ?_⟩, ⟨1, ?_⟩⟩
    · simp only [value, value_zeros, Nat.mul_zero, Nat.add_zero]
      exact Nat.one_le_pow _ _ (by omega)
    · simp only [value, value_zeros, Nat.mul_zero, Nat.add_zero, cut]; push_cast; omega
  split
  · rename_i g some
    have g0 : x.getD n 0 = 0 := by omega
    rw [g0, Nat.mul_zero, Nat.add_zero] at cut
    -- the number isn't 0
    have pos : 0 < value β x := by
      obtain ⟨y, hy, ny⟩ := List.any_eq_true.1 some
      apply Decidable.byContradiction; intro z
      have z : value β x = 0 := by omega
      have := value_zero_mem (show 0 < β by omega) z hy
      simp at ny; omega
    obtain ⟨cv, cm⟩ := value_complement (show 0 < β by omega) lm
    rw [lt] at cv
    have n0 : 0 < n := by
      apply Nat.pos_of_ne_zero; intro z; subst z; simp [value] at cut; omega
    obtain ⟨o2, w2⟩ := one_limb (β := β) (x := 2) hβ
    obtain ⟨sv, sl, sm⟩ := sum_right (by omega) (show [2].length ≤ ((x.take n).map (β - 1 - ·)).length by simp; omega) cm o2
    rw [w2] at sv
    simp only [List.length_map, lt] at sv sl
    generalize sum β ((x.take n).map (β - 1 - ·)) [2] = s at *
    have r := value_snoc (β := β) s.1 s.2.toNat
    rw [sl] at r
    refine ⟨⟨by simp [sl], Limbs.append.2 ⟨sm, Limbs.cons.2 ⟨by cases s.2 <;> simp <;> omega, .nil⟩⟩, ?_⟩, ⟨1, ?_⟩⟩
    · rw [r]; have := value_lt sm; rw [sl] at this
      cases c : s.2 <;> simp only [c, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at sv ⊢ <;> omega
    · rw [r]; generalize β ^ n = N at *; push_cast; omega
  · rename_i g none
    have z : value β x = 0 := by
      have : ∀ y ∈ x, y = 0 := by simpa using none
      exact value_of_zeros this
    exact ⟨h, ⟨0, by rw [z]; simp⟩⟩

/-- The highest of `n + 1` limbs, and the others. -/
theorem split_top {β n : Nat} {x : List Nat} (hl : x.length = n + 1) (hx : Limbs β x) :
    value β x = value β (x.take n) + β ^ n * x.getD n 0 ∧ (x.take n).length = n ∧ Limbs β (x.take n) ∧ x.getD n 0 < β
      ∧ value β (x.take n) < β ^ n := by
  have cut := value_take_drop (β := β) x n
  have lt : (x.take n).length = n := by simp [hl]
  rw [lt] at cut
  have d : x.drop n = [x.getD n 0] := by
    rw [List.drop_eq_getElem_cons (by rw [hl]; omega), List.drop_eq_nil_of_le (by rw [hl]; omega), List.getD,
      List.getElem?_eq_getElem (by rw [hl]; omega)]
    simp
  rw [d] at cut
  simp only [value, Nat.mul_zero, Nat.add_zero] at cut
  have vl := value_lt (hx.take n)
  rw [lt] at vl
  refine ⟨cut, lt, hx.take n, ?_, vl⟩
  have := hx (x.getD n 0) (by rw [List.getD, List.getElem?_eq_getElem (by rw [hl]; omega)]; simp)
  exact this

/-- `add` and `add_in`: `a + b` modulo `β^n + 1`. -/
def addF (β : Nat) (a b : List Nat) : List Nat :=
  let n := a.length - 1
  let s := sum β (a.take n) (b.take n)
  settle β s.1 (a.getD n 0 + b.getD n 0 + s.2.toNat : Nat)

theorem addF_right {β n : Nat} (hβ : 3 < β) {a b : List Nat} (ha : Residue β n a) (hb : Residue β n b) (n0 : 0 < n) :
    Residue β n (addF β a b) ∧ Same (β ^ n + 1) (value β (addF β a b)) (value β a + value β b) := by
  obtain ⟨ca, la, ma, ta, _⟩ := ha.split
  obtain ⟨cb, lb, mb, tb, _⟩ := hb.split
  simp only [addF, show a.length - 1 = n by have := ha.length; omega]
  obtain ⟨sv, sl, sm⟩ := sum_right (by omega) (show (b.take n).length ≤ (a.take n).length by omega) ma mb
  rw [la] at sv sl
  generalize sum β (a.take n) (b.take n) = s at *
  have c1 : s.2.toNat ≤ 1 := by cases s.2 <;> simp
  have top : ((a.getD n 0 + b.getD n 0 + s.2.toNat : Nat) : Int).natAbs < β := by
    simp only [Int.natAbs_natCast]; omega
  obtain ⟨r, e⟩ := settle_right (by omega) sm (by omega) top
  rw [sl] at r e
  refine ⟨r, e.trans ?_⟩
  rw [ca, cb]
  generalize a.getD n 0 = x at *
  generalize b.getD n 0 = y at *
  generalize s.2.toNat = c at *
  generalize β ^ n = N at *
  refine ⟨-((x + y + c : Nat) : Int), ?_⟩
  have sv : (value β s.1 : Int) = value β (a.take n) + value β (b.take n) - N * c := by
    have : (value β s.1 + N * c : Int) = value β (a.take n) + value β (b.take n) := by exact_mod_cast sv
    omega
  push_cast
  rw [sv]
  grind

/-- `sub` and `sub_in`: `a − b` modulo `β^n + 1`. -/
def subF (β : Nat) (a b : List Nat) : List Nat :=
  let n := a.length - 1
  let d := difference β (a.take n) (b.take n)
  settle β d.1 ((a.getD n 0 : Nat) - (b.getD n 0 : Nat) - (d.2.toNat : Nat))

theorem subF_right {β n : Nat} (hβ : 3 < β) {a b : List Nat} (ha : Residue β n a) (hb : Residue β n b) (n0 : 0 < n) :
    Residue β n (subF β a b) ∧ Same (β ^ n + 1) (value β (subF β a b)) (value β a - value β b) := by
  obtain ⟨ca, la, ma, ta, _⟩ := ha.split
  obtain ⟨cb, lb, mb, tb, _⟩ := hb.split
  simp only [subF, show a.length - 1 = n by have := ha.length; omega]
  obtain ⟨dv, dl, dm⟩ := difference_right (by omega) (show (b.take n).length ≤ (a.take n).length by omega) ma mb
  rw [la] at dv dl
  generalize difference β (a.take n) (b.take n) = d at *
  have c1 : d.2.toNat ≤ 1 := by cases d.2 <;> simp
  obtain ⟨r, e⟩ := settle_right (by omega) dm (by omega) (top := (a.getD n 0 : Nat) - (b.getD n 0 : Nat) - (d.2.toNat : Nat)) (by omega)
  rw [dl] at r e
  refine ⟨r, e.trans ?_⟩
  rw [ca, cb]
  generalize a.getD n 0 = x at *
  generalize b.getD n 0 = y at *
  generalize d.2.toNat = c at *
  generalize β ^ n = N at *
  refine ⟨(c : Int) - x + y, ?_⟩
  have dv : (value β d.1 : Int) = value β (a.take n) + N * c - value β (b.take n) := by
    have : (value β d.1 + value β (b.take n) : Int) = value β (a.take n) + N * c := by exact_mod_cast dv
    omega
  push_cast
  rw [dv]
  grind

/-! ## Products by a power of 2 -/

theorem shlFrom_carry (w k below : Nat) (xs : List Nat) : (shlFrom w k below xs).2 = xs.getLastD below >>> (w - k) := by
  induction xs generalizing below with
  | nil => simp [shlFrom]
  | cons x xs ih => simp only [shlFrom, ih, List.getLastD_cons]

/-- The algebra of `shift`: the value of `a·β^q·2^b` against what's settled, which is it but for a multiple of `β^n + 1`: `vx` is the low part less what
goes out above, `vm` the complement of the high part. -/
theorem shift_algebra {A vlow vhigh vl vh vm vx L2 H2 c P Q B : Int} (hA : A = vlow + Q * vhigh) (hL : vl + Q * L2 = vlow * B)
    (hH : vh + P * H2 = vhigh * B + L2) (hc : vm + vh + 1 = P) (hx : vx + (H2 + 1) = vl + Q * c) :
    A * (P * B) = vm + P * vx - (-c - 1) + (P * Q + 1) * (vh + P * H2 - c) := by
  have e1 : vx = vl + Q * c - H2 - 1 := by omega
  have e2 : vm = P - vh - 1 := by omega
  have e3 : vl = vlow * B - Q * L2 := by omega
  have e4 : vh = vhigh * B + L2 - P * H2 := by omega
  subst e1 e2 e3 hA e4
  grind

/-- The same for `−a·β^q·2^b`: `vx` is the complement `vm` of the low part and what goes out above. -/
theorem shift_algebra_less {A vlow vhigh vl vh vm vx L2 H2 c P Q B : Int} (hA : A = vlow + Q * vhigh) (hL : vl + Q * L2 = vlow * B)
    (hH : vh + P * H2 = vhigh * B + L2) (hc : vm + vl + 1 = Q) (hx : vx + Q * c = vm + (H2 + 1)) :
    -(A * (P * B)) = vh + P * vx - (c - 1) + (P * Q + 1) * (c - 1 - vh - P * H2) := by
  have e1 : vx = vm + H2 + 1 - Q * c := by omega
  have e2 : vm = Q - vl - 1 := by omega
  have e3 : vl = vlow * B - Q * L2 := by omega
  have e4 : vh = vhigh * B + L2 - P * H2 := by omega
  subst e1 e2 e3 hA e4
  grind

/-- `shl`: `xs·2^b` in as many limbs, from `below`, and the complement of each limb where `flip` says so. -/
def shlF (w b below : Nat) (flip : Bool) (xs : List Nat) : List Nat :=
  let r := (shlFrom w b below xs).1
  if flip then r.map (2 ^ w - 1 - ·) else r

/-- `shift`: `a·2^s` modulo `β^n + 1`, for `β = 2^w`. -/
def shiftF (w : Nat) (a : List Nat) (s : Nat) : List Nat :=
  let n := a.length - 1
  let neg := decide (w * n ≤ s)
  let s := if neg then s - w * n else s
  let q := s / w
  let b := s % w
  if a.getD n 0 ≠ 0 then
    let r := List.replicate q 0 ++ [2 ^ b] ++ List.replicate (n - q) 0
    if neg then r else negateF (2 ^ w) r
  else
    let low := (a.take n).take (n - q)
    let high := (a.take n).drop (n - q)
    let L := shlF w b 0 neg low
    let H := shlF w b (low.getLastD 0) (!neg) high
    let above := (a.take n).getLastD 0 >>> (w - b) + 1
    let x := if neg then sum (2 ^ w) L [above] else difference (2 ^ w) L [above]
    settle (2 ^ w) (H ++ x.1) ((if neg then (x.2.toNat : Int) else -(x.2.toNat : Int)) - 1)

/-- What's taken from `β^n·a` modulo `β^n + 1`. -/
theorem Same.times_power {n : Nat} (β : Nat) (a : Int) : Same (β ^ n + 1) (((β ^ n : Nat) : Int) * a) (-a) := ⟨a, by push_cast; grind⟩

theorem getLastD_lt {β : Nat} {xs : List Nat} (h : Limbs β xs) {d : Nat} (hd : d < β) : xs.getLastD d < β := by
  induction xs generalizing d with
  | nil => simpa
  | cons x xs ih => cases xs with
    | nil => simpa using (Limbs.cons.1 h).1
    | cons y ys =>
      have := ih (Limbs.cons.1 h).2 (Limbs.cons.1 h).1
      rw [List.getLastD_cons] at this
      rw [List.getLastD_cons, List.getLastD_cons]; exact this

theorem shiftF_right {w n : Nat} (hw : 2 ≤ w) {a : List Nat} (ha : Residue (2 ^ w) n a) (n0 : 0 < n) {s : Nat} (hs : s < 2 * (w * n)) :
    Residue (2 ^ w) n (shiftF w a s) ∧ Same ((2 ^ w) ^ n + 1) (value (2 ^ w) (shiftF w a s)) (value (2 ^ w) a * 2 ^ s) := by
  have hβ : 3 < 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simp at this; omega
  have hβ1 : 1 < 2 ^ w := by omega
  obtain ⟨ca, la, ma, ta, za⟩ := ha.split
  simp only [shiftF, show a.length - 1 = n by have := ha.length; omega]
  -- `2^s` is `β^q·2^b`, and `−` that for `s` past `w·n`
  generalize hneg : decide (w * n ≤ s) = neg
  obtain ⟨s', hs', pw⟩ : ∃ s', (if neg = true then s - w * n else s) = s' ∧ s' < w * n
      ∧ Same ((2 ^ w) ^ n + 1) ((2 : Int) ^ s) (if neg = true then -(2 : Int) ^ s' else (2 : Int) ^ s') := by
    refine ⟨_, rfl, ?_⟩
    cases neg
    · simp at hneg ⊢; exact ⟨by omega, Same.refl _ _⟩
    · simp at hneg ⊢
      refine ⟨by omega, ?_⟩
      have : (2 : Int) ^ s = ((2 ^ w) ^ n : Nat) * 2 ^ (s - w * n) := by
        push_cast; rw [← Int.pow_mul, ← Int.pow_add]; congr 1; omega
      rw [this]; exact Same.times_power _ _
  rw [hs']
  have q_lt : s' / w < n := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm]; exact pw.1
  have b_lt : s' % w < w := Nat.mod_lt _ (by omega)
  have split : (2 : Int) ^ s' = ((2 ^ w) ^ (s' / w) : Nat) * (2 ^ (s' % w) : Nat) := by
    push_cast; rw [← Int.pow_mul, ← Int.pow_add]; congr 1; exact (Nat.div_add_mod s' w).symm.trans (by rw [Nat.mul_comm])
  generalize s' / w = q at *
  generalize s' % w = b at *
  have pb : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by decide) b_lt
  have hN : (2 ^ w) ^ n = (2 ^ w) ^ q * (2 ^ w) ^ (n - q) := by rw [← Nat.pow_add]; congr 1; omega
  have P0 : 0 < (2 ^ w) ^ q := Nat.pow_pos (by omega)
  have Q1 : 2 ^ w ≤ (2 ^ w) ^ (n - q) := by
    have := Nat.pow_le_pow_right (show 0 < 2 ^ w by omega) (show 1 ≤ n - q by omega); simpa using this
  split
  · rename_i g
    have g1 : a.getD n 0 = 1 := by omega
    rw [g1, Nat.mul_one, za g1, Nat.zero_add] at ca
    -- `−2^s` or `2^s`
    have v : value (2 ^ w) (List.replicate q 0 ++ [2 ^ b] ++ List.replicate (n - q) 0) = (2 ^ w) ^ q * 2 ^ b := by
      rw [value_append, value_append, value_zeros, value_zeros]; simp [value]
    have r : Residue (2 ^ w) n (List.replicate q 0 ++ [2 ^ b] ++ List.replicate (n - q) 0) := by
      refine ⟨by simp; omega, Limbs.append.2 ⟨Limbs.append.2 ⟨.zeros (by omega) _, Limbs.cons.2 ⟨pb, .nil⟩⟩, .zeros (by omega) _⟩, ?_⟩
      rw [v, hN]; exact Nat.mul_le_mul_left _ (by omega)
    have ma : Same ((2 ^ w) ^ n + 1) (value (2 ^ w) a) (-1) := by rw [ca]; exact power_is_minus_one _ _
    have m := ma.mul pw.2
    cases neg
    · simp only [Bool.false_eq_true, ite_false] at m ⊢
      obtain ⟨r', f⟩ := negateF_right (by omega) r
      rw [v] at f
      refine ⟨r', f.trans (m.trans ⟨0, ?_⟩).symm⟩
      rw [split]; push_cast; omega
    · simp only [ite_true] at m ⊢
      refine ⟨r, (m.trans ⟨0, ?_⟩).symm⟩
      rw [v, split]; push_cast; omega
  · rename_i g
    have g0 : a.getD n 0 = 0 := by omega
    rw [g0, Nat.mul_zero, Nat.add_zero] at ca
    generalize a.take n = A at *
    have cutA := value_take_drop (β := 2 ^ w) A (n - q)
    have l1 : (A.take (n - q)).length = n - q := by simp; omega
    have l2 : (A.drop (n - q)).length = q := by simp; omega
    -- what goes out above: the highest bits of the highest limb
    have outer : (shlFrom w b ((A.take (n - q)).getLastD 0) (A.drop (n - q))).2 = A.getLastD 0 >>> (w - b) := by
      rw [shlFrom_carry]; congr 1
      have e : A = A.take (n - q) ++ A.drop (n - q) := (List.take_append_drop _ _).symm
      conv => rhs; rw [e]
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append]
      cases (A.drop (n - q)).getLast? <;> simp
    rw [l1] at cutA
    have ml : Limbs (2 ^ w) (A.take (n - q)) := ma.take _
    have mh : Limbs (2 ^ w) (A.drop (n - q)) := ma.drop _
    simp only [shlF]
    rw [← outer]
    generalize A.take (n - q) = low at *
    generalize A.drop (n - q) = high at *
    have last := getLastD_lt ml (show 0 < 2 ^ w by omega)
    obtain ⟨vL, lL, mL, cL⟩ := shlFrom_right (show b ≤ w by omega) ml (show 0 < 2 ^ w by omega)
    obtain ⟨vH, lH, mH, cH⟩ := shlFrom_right (show b ≤ w by omega) mh last
    have carry := shlFrom_carry w b 0 low
    rw [Nat.shiftRight_eq_div_pow] at carry
    rw [l1, Nat.zero_div, Nat.add_zero] at vL
    rw [l2] at vH lH
    rw [l1] at lL
    rw [← carry] at vH
    generalize shlFrom w b 0 low = L at *
    generalize shlFrom w b (low.getLastD 0) high = H at *
    obtain ⟨o2, w2⟩ := one_limb (β := 2 ^ w) (x := H.2 + 1) (by omega)
    have m := (Same.refl ((2 ^ w) ^ n + 1) (value (2 ^ w) a : Int)).mul pw.2
    rw [split] at m
    cases neg
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at m ⊢
      -- the complement of the high limbs, and above it the low ones less what goes out
      obtain ⟨vc, mc⟩ := value_complement (show 0 < 2 ^ w by omega) mH
      rw [lH] at vc
      obtain ⟨dv, dl, dm⟩ := difference_right hβ1 (show [H.2 + 1].length ≤ L.1.length by simp; omega) mL o2
      rw [w2, lL] at dv
      rw [lL] at dl
      generalize difference (2 ^ w) L.1 [H.2 + 1] = d at *
      have c2 : d.2.toNat ≤ 1 := by cases d.2 <;> simp
      have ll : (H.1.map (2 ^ w - 1 - ·) ++ d.1).length = n := by simp [lH, dl]; omega
      have vlo : value (2 ^ w) (H.1.map (2 ^ w - 1 - ·) ++ d.1) = value (2 ^ w) (H.1.map (2 ^ w - 1 - ·)) + (2 ^ w) ^ q * value (2 ^ w) d.1 := by
        rw [value_append, List.length_map, lH]
      obtain ⟨r, e⟩ := settle_right hβ1 (Limbs.append.2 ⟨mc, dm⟩) (by omega) (top := -(d.2.toNat : Int) - 1) (by omega)
      rw [ll] at r e
      refine ⟨r, e.trans (m.trans ?_).symm⟩
      rw [vlo, ca, cutA]
      generalize value (2 ^ w) (H.1.map (2 ^ w - 1 - ·)) = vm at *
      generalize value (2 ^ w) d.1 = vx at *
      generalize value (2 ^ w) L.1 = vl at *
      generalize value (2 ^ w) H.1 = vh at *
      generalize value (2 ^ w) low = vlow at *
      generalize value (2 ^ w) high = vhigh at *
      generalize d.2.toNat = c at *
      generalize (2 ^ w) ^ q = P at *
      generalize (2 ^ w) ^ (n - q) = Q at *
      generalize (2 ^ w) ^ n = N at *
      subst hN
      refine ⟨vh + P * H.2 - c, ?_⟩
      have vL : (vl + Q * L.2 : Int) = vlow * (2 ^ b : Nat) := by exact_mod_cast vL
      have vH : (vh + P * H.2 : Int) = vhigh * (2 ^ b : Nat) + L.2 := by exact_mod_cast vH
      have vc : (vm + vh + 1 : Int) = P := by exact_mod_cast vc
      have dv : (vx + (H.2 + 1) : Int) = vl + Q * c := by exact_mod_cast dv
      simp only [Int.natCast_add, Int.natCast_mul]
      exact shift_algebra rfl vL vH vc dv
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at m ⊢
      -- the high limbs, and above them the complement of the low ones and what goes out
      obtain ⟨vc, mc⟩ := value_complement (show 0 < 2 ^ w by omega) mL
      rw [lL] at vc
      have lc : (L.1.map (2 ^ w - 1 - ·)).length = n - q := by simp [lL]
      obtain ⟨dv, dl, dm⟩ := sum_right hβ1 (show [H.2 + 1].length ≤ (L.1.map (2 ^ w - 1 - ·)).length by simp; omega) mc o2
      rw [w2, lc] at dv
      rw [lc] at dl
      generalize sum (2 ^ w) (L.1.map (2 ^ w - 1 - ·)) [H.2 + 1] = d at *
      have c2 : d.2.toNat ≤ 1 := by cases d.2 <;> simp
      have ll : (H.1 ++ d.1).length = n := by simp [lH, dl]; omega
      have vlo : value (2 ^ w) (H.1 ++ d.1) = value (2 ^ w) H.1 + (2 ^ w) ^ q * value (2 ^ w) d.1 := by rw [value_append, lH]
      obtain ⟨r, e⟩ := settle_right hβ1 (Limbs.append.2 ⟨mH, dm⟩) (by omega) (top := (d.2.toNat : Int) - 1) (by omega)
      rw [ll] at r e
      refine ⟨r, e.trans (m.trans ?_).symm⟩
      rw [vlo, ca, cutA]
      generalize value (2 ^ w) (L.1.map (2 ^ w - 1 - ·)) = vm at *
      generalize value (2 ^ w) d.1 = vx at *
      generalize value (2 ^ w) L.1 = vl at *
      generalize value (2 ^ w) H.1 = vh at *
      generalize value (2 ^ w) low = vlow at *
      generalize value (2 ^ w) high = vhigh at *
      generalize d.2.toNat = c at *
      generalize (2 ^ w) ^ q = P at *
      generalize (2 ^ w) ^ (n - q) = Q at *
      generalize (2 ^ w) ^ n = N at *
      subst hN
      refine ⟨c - 1 - vh - P * H.2, ?_⟩
      have vL : (vl + Q * L.2 : Int) = vlow * (2 ^ b : Nat) := by exact_mod_cast vL
      have vH : (vh + P * H.2 : Int) = vhigh * (2 ^ b : Nat) + L.2 := by exact_mod_cast vH
      have vc : (vm + vl + 1 : Int) = Q := by exact_mod_cast vc
      have dv : (vx + Q * c : Int) = vm + (H.2 + 1) := by exact_mod_cast dv
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_neg]
      exact shift_algebra_less rfl vL vH vc dv

end BigNumbers

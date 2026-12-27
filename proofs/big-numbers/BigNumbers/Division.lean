import BigNumbers.Sums
import BigNumbers.ByTwo

/-!
# Division limb by limb

A divisor of two limbs or more, each limb of the quotient from the three highest limbs that are left and the two highest of the divisor, and a row of
products taken from the others (`byDigits_right`). And a quotient alone, for whose lower limbs less and less of the divisor is looked at (`byDigits_cut`): it's
near the right one (`Near`), which is the right one or one more, and the right one where what's left has more in its highest limb than there are limbs in the
quotient (`Near.right`).

| here | in the code | as read |
|---|---|---|
| `turn` | `engines/slean-base/src/mag/div.rs` `turn` | `06b44749` |
| `turn`, of the first limbs | `engines/slean-base/src/mag/div.rs` `first` | `af6fe472` |
| `turns`, `subMul` | `engines/slean-base/src/mag/div.rs` `sub_mul` | `31d9d905` |
| `digit`, `byDigits` | `engines/slean-base/src/mag/div.rs` `by_digits` | `af913dbc` |
-/

namespace BigNumbers

/-! ## A row of products, taken from a number -/

/-- `turn`: so many limbs at once. -/
def turn (β : Nat) (r a : List Nat) (x above : Nat) : List Nat × Nat :=
  let low := a.map (· * x % β)
  let high := a.map (· * x / β)
  let s := row (carryingAdd β) false low (above :: high.dropLast)
  let t := row (borrowingSub β) false r s.1
  (t.1, high.getLastD 0 + s.2.toNat + t.2.toNat)

/-- `sub_mul`'s turns of four limbs. -/
def turns (β x : Nat) : (n : Nat) → (r a : List Nat) → (above : Nat) → List Nat × Nat
  | 0, _, _, above => ([], above)
  | n + 1, r, a, above =>
    let s := turn β (r.take 4) (a.take 4) x above
    let more := turns β x n (r.drop 4) (a.drop 4) s.2
    (s.1 ++ more.1, more.2)

/-- `sub_mul`: what's left by a division of the length by 4 first, and then four at a time. -/
def subMul (β : Nat) (r a : List Nat) (x : Nat) : List Nat × Nat :=
  let k := r.length % 4
  let few := if k = 0 then ([], 0) else turn β (r.take k) (a.take k) x 0
  let more := turns β x (r.length / 4) (r.drop k) (a.drop k) few.2
  (few.1 ++ more.1, more.2)

/-- The two halves of each product. -/
theorem lowAndHigh {β x : Nat} (hx : x < β) {a : List Nat} (ha : Limbs β a) :
    value β (a.map (· * x % β)) + β * value β (a.map (· * x / β)) = value β a * x ∧ Limbs β (a.map (· * x % β)) ∧ Limbs β (a.map (· * x / β)) := by
  have hβ : 0 < β := by omega
  induction a with
  | nil => simp [value, Limbs.nil]
  | cons y a ih =>
    obtain ⟨hy, ha⟩ := Limbs.cons.1 ha
    obtain ⟨v, l, h⟩ := ih ha
    refine ⟨?_, Limbs.cons.2 ⟨Nat.mod_lt _ hβ, l⟩, Limbs.cons.2 ⟨?_, h⟩⟩
    · have := Nat.div_add_mod (y * x) β
      simp only [List.map_cons, value]
      generalize y * x / β = q at *
      generalize y * x % β = r at *
      grind
    · rw [Nat.div_lt_iff_lt_mul hβ]
      exact Nat.mul_lt_mul_of_lt_of_lt hy hx

theorem value_dropLast {β : Nat} {a : List Nat} (h : a ≠ []) : value β a = value β a.dropLast + β ^ (a.length - 1) * a.getLastD 0 := by
  obtain ⟨as, x, rfl⟩ : ∃ as x, a = as ++ [x] := ⟨_, _, (List.dropLast_concat_getLast h).symm⟩
  simp [value_append, value]

theorem turn_right {β x above : Nat} {r a : List Nat} (h : r.length = a.length) (a0 : a ≠ []) (hr : Limbs β r) (ha : Limbs β a) (hx : x < β)
    (hb : above < β) :
    value β (turn β r a x above).1 + value β a * x + above = value β r + β ^ r.length * (turn β r a x above).2
      ∧ (turn β r a x above).1.length = r.length ∧ Limbs β (turn β r a x above).1 ∧ (turn β r a x above).2 < β := by
  obtain ⟨p, l, g⟩ := lowAndHigh hx ha
  simp only [turn]
  have hl : (a.map (· * x % β)).length = a.length := by simp
  have hh : (a.map (· * x / β)).length = a.length := by simp
  have h0 : a.map (· * x / β) ≠ [] := by simpa using a0
  generalize a.map (· * x % β) = low at *
  generalize a.map (· * x / β) = high at *
  have len : 0 < a.length := List.length_pos_iff.2 a0
  have e := value_dropLast (β := β) h0
  have m : (above :: high.dropLast).length = a.length := by simp; omega
  have lm : Limbs β (above :: high.dropLast) := Limbs.cons.2 ⟨hb, fun y hy => g y (List.dropLast_subset _ hy)⟩
  obtain ⟨s1, s2, s3⟩ := row_add false (hl.trans m.symm) l lm
  generalize row (carryingAdd β) false low (above :: high.dropLast) = s at *
  obtain ⟨t1, t2, t3⟩ := row_sub false (h.trans (hl.symm.trans s2.symm)) hr s3
  generalize row (borrowingSub β) false r s.1 = t at *
  rw [hh] at e
  rw [hl] at s1
  simp only [value, Bool.toNat_false, Nat.add_zero] at s1 t1
  generalize high.getLastD 0 = top at *
  rw [h] at t1 t2 ⊢
  have bound : value β t.1 + value β a * x + above = value β r + β ^ a.length * (top + s.2.toNat + t.2.toNat) := by
    have w : β ^ a.length = β * β ^ (a.length - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [← p, e]
    generalize value β high.dropLast = c at *
    generalize β ^ (a.length - 1) = N at *
    rw [w] at s1 t1 ⊢
    grind
  refine ⟨bound, t2, t3, ?_⟩
  have b1 := value_lt t3
  have b2 := value_lt ha
  rw [t2] at b1
  have pos : 0 < β ^ a.length := Nat.pow_pos (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := β ^ a.length)
  have b3 : value β a * x ≤ (β ^ a.length - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)
  have b4 : (β ^ a.length - 1) * (β - 1) + β ^ a.length + (β - 1) = β ^ a.length * β := by
    obtain ⟨c, hc⟩ : ∃ c, β ^ a.length = c + 1 := ⟨β ^ a.length - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
    rw [hc]; subst hb; simp only [Nat.add_sub_cancel]; grind
  omega

theorem turns_right {β x : Nat} (hx : x < β) (n above : Nat) {r a : List Nat} (h : r.length = a.length) (hn : r.length = 4 * n) (hr : Limbs β r)
    (ha : Limbs β a) (hb : above < β) :
    value β (turns β x n r a above).1 + value β a * x + above = value β r + β ^ r.length * (turns β x n r a above).2
      ∧ (turns β x n r a above).1.length = r.length ∧ Limbs β (turns β x n r a above).1 ∧ (turns β x n r a above).2 < β := by
  induction n generalizing r a above with
  | zero =>
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr0; subst ha0
    simp [turns, value, Limbs.nil, hb]
  | succ n ih =>
    have r4 : (r.take 4).length = 4 := by simp; omega
    have a4 : (a.take 4).length = 4 := by simp; omega
    obtain ⟨v, l, m, b⟩ := turn_right (r4.trans a4.symm) (by intro h0; rw [h0] at a4; simp at a4) (hr.take 4) (ha.take 4) hx hb
    simp only [turns]
    generalize turn β (r.take 4) (a.take 4) x above = s at *
    obtain ⟨v', l', m', b'⟩ := ih s.2 (r := r.drop 4) (a := a.drop 4) (by simp [h]) (by simp; omega) (hr.drop 4) (ha.drop 4) b
    generalize turns β x n (r.drop 4) (a.drop 4) s.2 = more at *
    refine ⟨?_, by simp [l, l']; omega, Limbs.append.2 ⟨m, m'⟩, b'⟩
    have er := value_take_drop (β := β) r 4
    have ea := value_take_drop (β := β) a 4
    rw [r4] at er v; rw [a4] at ea
    have w : β ^ r.length = β ^ 4 * β ^ (r.drop 4).length := by rw [← Nat.pow_add]; congr 1; simp; omega
    rw [value_append, l, r4, er, ea, w]
    grind

theorem subMul_right {β x : Nat} (hx : x < β) {r a : List Nat} (h : r.length = a.length) (hr : Limbs β r) (ha : Limbs β a) :
    value β (subMul β r a x).1 + value β a * x = value β r + β ^ r.length * (subMul β r a x).2
      ∧ (subMul β r a x).1.length = r.length ∧ Limbs β (subMul β r a x).1 ∧ (subMul β r a x).2 < β := by
  simp only [subMul]
  have hk : r.length % 4 ≤ r.length := Nat.mod_le _ _
  have dm := Nat.div_add_mod r.length 4
  have rk : (r.take (r.length % 4)).length = r.length % 4 := by simp; omega
  have ak : (a.take (r.length % 4)).length = r.length % 4 := by simp; omega
  obtain ⟨v, l, m, b⟩ : value β (if r.length % 4 = 0 then ([], 0) else turn β (r.take (r.length % 4)) (a.take (r.length % 4)) x 0).1
        + value β (a.take (r.length % 4)) * x
      = value β (r.take (r.length % 4)) + β ^ (r.length % 4) * (if r.length % 4 = 0 then ([], 0) else turn β (r.take (r.length % 4)) (a.take (r.length % 4)) x 0).2
      ∧ (if r.length % 4 = 0 then ([], 0) else turn β (r.take (r.length % 4)) (a.take (r.length % 4)) x 0).1.length = r.length % 4
      ∧ Limbs β (if r.length % 4 = 0 then ([], 0) else turn β (r.take (r.length % 4)) (a.take (r.length % 4)) x 0).1
      ∧ (if r.length % 4 = 0 then ([], 0) else turn β (r.take (r.length % 4)) (a.take (r.length % 4)) x 0).2 < β := by
    by_cases z : r.length % 4 = 0
    · simp [z, value, Limbs.nil]; omega
    · simp only [z, ite_false]
      obtain ⟨v, l, m, b⟩ := turn_right (rk.trans ak.symm) (by intro h0; rw [h0] at ak; simp at ak; omega) (hr.take _) (ha.take _) hx
        (show 0 < β by omega)
      rw [rk] at v l
      exact ⟨by simpa using v, l, m, b⟩
  generalize (if r.length % 4 = 0 then ([], 0) else turn β (r.take (r.length % 4)) (a.take (r.length % 4)) x 0 : List Nat × Nat) = few at *
  obtain ⟨v', l', m', b'⟩ := turns_right hx (r.length / 4) few.2 (r := r.drop (r.length % 4)) (a := a.drop (r.length % 4)) (by simp [h]) (by simp; omega)
    (hr.drop _) (ha.drop _) b
  generalize turns β x (r.length / 4) (r.drop (r.length % 4)) (a.drop (r.length % 4)) few.2 = more at *
  refine ⟨?_, by simp [l, l']; omega, Limbs.append.2 ⟨m, m'⟩, b'⟩
  have er := value_take_drop (β := β) r (r.length % 4)
  have ea := value_take_drop (β := β) a (r.length % 4)
  rw [rk] at er; rw [ak] at ea
  have w : β ^ r.length = β ^ (r.length % 4) * β ^ (r.drop (r.length % 4)).length := by rw [← Nat.pow_add]; congr 1; simp; omega
  rw [value_append, l, ea, w]
  generalize β ^ (r.length % 4) = N at *
  generalize β ^ (r.drop (r.length % 4)).length = M at *
  rw [er]
  grind

/-! ## A quotient's limb, or as many of them as are found at once -/

/-- **One correction is enough.** A number `N = W + S·T` is to be divided by `D = L + S·H`, for a quotient below `B`, where `H`, the highest limbs of the
divisor, is at least `B`: it has one limb more than the quotient. `q` is the quotient of the highest limbs `T` by `H`, or the largest there may be. Then it's
the quotient, or one more, and the lower limbs say which: whether what's left is as large as their product. -/
theorem trial {D H L S N T W B q r : Nat} (hD : D = L + S * H) (hN : N = W + S * T) (hL : L < S) (hW : W < S) (hH : B ≤ H) (hT : T = q * H + r)
    (hq : q < B) (hr : r < H ∨ q + 1 = B) (lt : N < B * D) :
    (q * L ≤ W + S * r → N / D = q ∧ N % D + q * L = W + S * r) ∧ (W + S * r < q * L → N / D + 1 = q ∧ N % D + q * L = W + S * r + D) := by
  have e : N + q * L = q * D + (W + S * r) := by subst hD hN hT; grind
  have small : q * L < D := by
    have h1 : q * L ≤ q * S := Nat.mul_le_mul_left _ (Nat.le_of_lt hL)
    have h2 : (q + 1) * S ≤ H * S := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h2
    rw [Nat.mul_comm H] at h2
    omega
  constructor
  · intro h
    have bound : N < q * D + D := by
      rcases hr with hr | hr
      · have : S * (r + 1) ≤ S * H := Nat.mul_le_mul_left _ hr
        rw [Nat.mul_succ] at this
        omega
      · rw [← hr, Nat.succ_mul] at lt; exact lt
    obtain ⟨o, o'⟩ := only (n := N) (d := D) (a := q) (b := N - q * D) (by omega) (by omega)
    rw [o, o']; omega
  · intro h
    have q0 : 0 < q := by
      apply Nat.pos_of_ne_zero; intro z; rw [z, Nat.zero_mul] at h; omega
    have m : (q - 1) * D + D = q * D := by rw [← Nat.succ_mul]; congr 1; omega
    obtain ⟨o, o'⟩ := only (n := N) (d := D) (a := q - 1) (b := N - (q - 1) * D) (by omega) (by omega)
    rw [o, o']; omega

/-- A number that has the top bit set, for its limbs are a divisor that's shifted for it. -/
def Top (β : Nat) (d1 : Nat) : Prop := β ≤ 2 * d1 ∧ d1 < β

/-- One step of `by_digits`: a limb of the quotient, from the two highest limbs `top` that are left, the next one `u0` and the lower ones `rest`, of which
there are as many as the divisor has below its two highest, `low`. What's left of them, and the two highest ones of that. -/
def digit (β : Nat) (low rest : List Nat) (u0 top d1 d0 v : Nat) : Nat × List Nat × Nat :=
  let dd := two β d1 d0
  let q := if top < dd then (div3by2 β top u0 d1 d0 v, false) else ((β - 1, (dd + u0) % (β * β)), decide (β * β ≤ dd + u0))
  let s := subMul β rest low q.1.1
  let below := decide (q.1.2 < s.2)
  let t := (q.1.2 + β * β - s.2) % (β * β)
  if below && !q.2 then
    let a := sum β s.1 low
    (q.1.1 - 1, a.1, (t + dd + a.2.toNat) % (β * β))
  else (q.1.1, s.1, t)

theorem digit_right {β u0 top d1 d0 : Nat} {low rest : List Nat} (hd : Top β d1) (lt0 : d0 < β) (h : rest.length = low.length) (hl : Limbs β low)
    (hr : Limbs β rest) (h0 : u0 < β) (lt : value β rest + β ^ low.length * (top * β + u0) < β * (value β low + β ^ low.length * two β d1 d0)) :
    let s := digit β low rest u0 top d1 d0 (reciprocal3by2 β d1 d0)
    s.1 = (value β rest + β ^ low.length * (top * β + u0)) / (value β low + β ^ low.length * two β d1 d0)
      ∧ value β s.2.1 + β ^ low.length * s.2.2 = (value β rest + β ^ low.length * (top * β + u0)) % (value β low + β ^ low.length * two β d1 d0)
      ∧ s.1 < β ∧ s.2.1.length = low.length ∧ Limbs β s.2.1 := by
  obtain ⟨norm, lt1⟩ := hd
  have hβ : 1 < β := by omega
  have hB : β * β ≤ 2 * two β d1 d0 := by
    have := Nat.mul_le_mul_right β norm
    simp only [two]; grind
  have hββ : β * 2 ≤ β * β := Nat.mul_le_mul_left _ hβ
  have hD1 : two β d1 d0 < β * β := by
    have := Nat.mul_le_mul_right β lt1
    rw [Nat.succ_mul] at this
    simp only [two]; omega
  obtain ⟨k, hk, k0, k1, _⟩ := reciprocal3by2_right lt1 norm lt0
  have pos : 0 < β ^ low.length := Nat.pow_pos (by omega)
  have vl := value_lt hl
  have vr := value_lt hr
  rw [h] at vr
  -- the two highest limbs are at most the divisor's
  have top_le : top ≤ two β d1 d0 := by
    apply Nat.le_of_lt_add_one
    apply Nat.lt_of_mul_lt_mul_left (a := β * β ^ low.length)
    have : β * (value β low + β ^ low.length * two β d1 d0) ≤ β * β ^ low.length * (two β d1 d0 + 1) := by
      rw [Nat.mul_assoc, Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have : β * β ^ low.length * top ≤ value β rest + β ^ low.length * (top * β + u0) := by grind
    omega
  simp only [digit]
  -- the quotient of the highest limbs, or the largest one, and what it leaves
  obtain ⟨q, r, over, hq, qlt, hT, hr', ho, hro⟩ : ∃ q r over, (if top < two β d1 d0 then (div3by2 β top u0 d1 d0 (reciprocal3by2 β d1 d0), false)
        else ((β - 1, (two β d1 d0 + u0) % (β * β)), decide (β * β ≤ two β d1 d0 + u0))) = ((q, r), over)
      ∧ q < β ∧ top * β + u0 = q * two β d1 d0 + (r + β * β * over.toNat) ∧ (r + β * β * over.toNat < two β d1 d0 ∨ q + 1 = β)
      ∧ r < β * β ∧ (over = false ∨ β ≤ r + β * β * over.toNat) := by
    by_cases g : top < two β d1 d0
    · have big := div3by2_right lt1 norm lt0 g h0 hk k0 k1
      have hd : 0 < two β d1 d0 := by omega
      refine ⟨_, _, false, by simp only [g, ite_true, big]; rfl, ?_, ?_, .inl ?_, ?_, .inl rfl⟩
      · rw [Nat.div_lt_iff_lt_mul hd]
        have := Nat.mul_le_mul_right β g
        rw [Nat.succ_mul, Nat.mul_comm (two β d1 d0)] at this
        omega
      · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]; exact (Nat.div_add_mod' _ _).symm
      · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]; exact Nat.mod_lt _ hd
      · exact Nat.lt_trans (Nat.mod_lt _ hd) hD1
    · have e : top = two β d1 d0 := by omega
      refine ⟨_, _, _, by simp only [g, ite_false]; rfl, by omega, ?_, .inr (by omega), Nat.mod_lt _ (by omega), ?_⟩
      · have w : (two β d1 d0 + u0) % (β * β) + β * β * (decide (β * β ≤ two β d1 d0 + u0)).toNat = two β d1 d0 + u0 := by
          by_cases o : β * β ≤ two β d1 d0 + u0
          · rw [Nat.mod_eq_sub_mod o, Nat.mod_eq_of_lt (by omega)]; simp [o]
          · rw [Nat.mod_eq_of_lt (by omega)]; simp [o]
        rw [w, e]
        obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; grind
      · by_cases o : β * β ≤ two β d1 d0 + u0
        · right; simp [o]; omega
        · left; simp [o]
  rw [hq]
  simp only
  obtain ⟨m, ml, mm, mb⟩ := subMul_right qlt h hr hl
  generalize subMul β rest low q = s at *
  rw [h] at m ml
  have vs := value_lt mm
  rw [ml] at vs
  have step := trial (D := value β low + β ^ low.length * two β d1 d0) (N := value β rest + β ^ low.length * (top * β + u0)) rfl rfl vl vr
    (show β ≤ two β d1 d0 by omega) hT qlt hr' lt
  generalize two β d1 d0 = dd at *
  generalize hD : value β low + β ^ low.length * dd = D at *
  generalize value β rest + β ^ low.length * (top * β + u0) = N at *
  have hDlt : D < β ^ low.length * (β * β) := by
    have : β ^ low.length * (dd + 1) ≤ β ^ low.length * (β * β) := Nat.mul_le_mul_left _ hD1
    rw [Nat.mul_succ] at this; omega
  have nD : N % D < D := Nat.mod_lt _ (by have := Nat.mul_pos pos (show 0 < dd by omega); omega)
  generalize hS : β ^ low.length = S at *
  generalize hR : r + β * β * over.toNat = R at *
  rw [Nat.mul_comm (value β low)] at m
  by_cases neg : R < s.2
  · -- it was one more
    have ov : over = false := by
      rcases hro with o | o
      · exact o
      · omega
    subst ov
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hR
    subst hR
    have low_neg : value β rest + S * r < q * value β low := by
      have : S * (r + 1) ≤ S * s.2 := Nat.mul_le_mul_left _ neg
      rw [Nat.mul_succ] at this; omega
    obtain ⟨o, o'⟩ := step.2 low_neg
    have c : (decide (r < s.2) && !false) = true := by simp [neg]
    simp only [c, ite_true]
    obtain ⟨a1, a2, a3⟩ := sum_right hβ (show low.length ≤ s.1.length by omega) mm hl
    generalize sum β s.1 low = a at *
    rw [ml, hS] at a1
    rw [ml] at a2
    have t : (r + β * β - s.2) % (β * β) = r + β * β - s.2 := Nat.mod_eq_of_lt (by omega)
    rw [t]
    -- the sum is what's left, which has room in two limbs above the others
    have w : value β a.1 + S * (r + β * β - s.2 + dd + a.2.toNat) = N % D + S * (β * β) := by
      have k1 : S * (r + β * β - s.2 + dd + a.2.toNat) + S * s.2 = S * r + S * (β * β) + S * dd + S * a.2.toNat := by
        rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
      omega
    have k2 : β * β ≤ r + β * β - s.2 + dd + a.2.toNat := by
      apply Nat.le_of_lt_add_one
      apply Nat.lt_of_mul_lt_mul_left (a := S)
      have va := value_lt a3
      rw [a2, hS] at va
      rw [Nat.mul_succ]; omega
    have k3 : r + β * β - s.2 + dd + a.2.toNat < β * β + β * β := by
      apply Nat.lt_of_mul_lt_mul_left (a := S)
      have : S * (β * β + β * β) = S * (β * β) + S * (β * β) := Nat.mul_add _ _ _
      omega
    have k4 : (r + β * β - s.2 + dd + a.2.toNat) % (β * β) = r + β * β - s.2 + dd + a.2.toNat - β * β := by
      rw [Nat.mod_eq_sub_mod k2, Nat.mod_eq_of_lt (by omega)]
    rw [k4]
    refine ⟨by rw [← o, Nat.add_sub_cancel], ?_, by omega, a2, a3⟩
    have k5 : S * (r + β * β - s.2 + dd + a.2.toNat - β * β) + S * (β * β) = S * (r + β * β - s.2 + dd + a.2.toNat) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  · -- it was right
    have low_pos : q * value β low ≤ value β rest + S * R := by
      have : S * s.2 ≤ S * R := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨o, o'⟩ := step.1 low_pos
    have c : (decide (r < s.2) && !over) = false := by
      cases over
      · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hR
        simp; omega
      · simp
    simp only [c, Bool.false_eq_true, ite_false]
    have w : value β s.1 + S * (R - s.2) = N % D := by
      have : S * (R - s.2) + S * s.2 = S * R := by rw [← Nat.mul_add]; congr 1; omega
      omega
    have k3 : R - s.2 < β * β := by
      apply Nat.lt_of_mul_lt_mul_left (a := S); omega
    have t : (r + β * β - s.2) % (β * β) = R - s.2 := by
      cases over
      · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hR
        rw [show r + β * β - s.2 = R - s.2 + β * β by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k3]
      · simp only [Bool.toNat_true, Nat.mul_one] at hR
        rw [show r + β * β - s.2 = R - s.2 by omega, Nat.mod_eq_of_lt k3]
    rw [t]
    exact ⟨o.symm, w, qlt, ml, mm⟩

/-! ## Limb by limb -/

/-- The order of two numbers of as many limbs, zeros above them or not. -/
theorem cmpMag_same {β : Nat} {a b : List Nat} (h : a.length = b.length) (ha : Limbs β a) (hb : Limbs β b) :
    cmpMag a b = compare (value β a) (value β b) := by
  simp only [cmpMag, h, ne_eq, not_true_eq_false, ite_false]
  rw [cmpDown_right (β := β) (by simpa using h) ha.reverse hb.reverse, List.reverse_reverse, List.reverse_reverse]

/-- The largest limbs. -/
theorem value_max {β : Nat} (hβ : 0 < β) (n : Nat) : value β (List.replicate n (β - 1)) + 1 = β ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
    simp only [List.replicate_succ, value, Nat.pow_succ, Nat.add_sub_cancel] at *
    generalize value (b + 1) (List.replicate n b) = x at *
    rw [← ih]; grind

theorem Limbs.max {β : Nat} (hβ : 0 < β) (n : Nat) : Limbs β (List.replicate n (β - 1)) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; omega

/-- `by_digits`: `i` limbs of the quotient, by the divisor `dl ++ [d0, d1]`. `us` are the limbs that are left below the two highest ones, which are `top`.
With `cut` each limb is found by so many of the highest ones of the divisor that there's one more than limbs of the quotient left. What's left of the number,
and the quotient. -/
def byDigits (β : Nat) (cut : Bool) (dl : List Nat) (d1 d0 v : Nat) : (i : Nat) → (us : List Nat) → (top : Nat) → List Nat × List Nat
  | 0, us, top => (us ++ [top % β, top / β], [])
  | i + 1, us, top =>
    let p := if cut then dl.length - i else 0
    let low := dl.drop p
    let w := us.drop (i + p)
    if cut && decide (two β d1 d0 ≤ top) && (cmpMag (w.drop 1) low).isGE then
      (us.take (dl.length + 1) ++ [0], List.replicate (i + 1) (β - 1))
    else
      let s := digit β low (w.take low.length) (w.getD low.length 0) top d1 d0 v
      let more := byDigits β cut dl d1 d0 v i (us.take (i + p) ++ s.2.1) s.2.2
      (more.1, more.2 ++ [s.1])

/-- The last limb. -/
theorem drop_one {L : Nat} {xs : List Nat} (h : xs.length = L + 1) : xs.drop L = [xs.getD L 0] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  simp [List.getD, List.getElem?_eq_getElem (show L < xs.length by omega)]

/-- A number by its last limb and the others, and by its first one and the others. -/
theorem value_ends {β L : Nat} {xs : List Nat} (h : xs.length = L + 1) :
    value β (xs.take L) + β ^ L * xs.getD L 0 = xs.getD 0 0 + β * value β (xs.drop 1) := by
  have a := value_take_drop (β := β) xs L
  have l : (xs.take L).length = L := by simp; omega
  rw [l, drop_one h] at a
  simp only [value, Nat.mul_zero, Nat.add_zero] at a
  rw [← a]
  cases xs with
  | nil => simp at h
  | cons x xs => simp [value]

/-- The number that a step looks at: the limbs from the `q`-th one on, of which there's one more than the divisor has below its two highest. -/
theorem number_split {β q L : Nat} {us : List Nat} (h : us.length = q + L + 1) (top : Nat) :
    value β us + β ^ us.length * top
      = value β (us.take q) + β ^ q * (value β ((us.drop q).take L) + β ^ L * (top * β + (us.drop q).getD L 0)) := by
  have a := value_take_drop (β := β) us q
  have la : (us.take q).length = q := by simp; omega
  have b := value_take_drop (β := β) (us.drop q) L
  have lb : ((us.drop q).take L).length = L := by simp; omega
  rw [la] at a; rw [lb, drop_one (xs := us.drop q) (L := L) (by simp; omega)] at b
  simp only [value, Nat.mul_zero, Nat.add_zero] at b
  rw [a, b, h, Nat.pow_succ, Nat.pow_add]
  grind

/-- A step of a division, and what's left of it: the higher limbs of the quotient, and the lower ones. -/
theorem compose {D U U2 q S : Nat} (h : U = S * q * D + U2) (D0 : 0 < D) : U / D = U2 / D + S * q ∧ U % D = U2 % D := by
  subst h
  exact ⟨by rw [Nat.mul_comm (S * q), Nat.mul_add_div D0, Nat.add_comm], by rw [Nat.mul_comm (S * q), Nat.mul_add_mod]⟩

theorem byDigits_right {β d1 d0 : Nat} {dl : List Nat} (hd : Top β d1) (lt0 : d0 < β) (hl : Limbs β dl) (i : Nat) {us : List Nat} {top : Nat}
    (h : us.length = i + dl.length) (hu : Limbs β us)
    (lt : value β us + β ^ us.length * top < β ^ i * (value β dl + β ^ dl.length * two β d1 d0)) :
    let r := byDigits β false dl d1 d0 (reciprocal3by2 β d1 d0) i us top
    value β r.2 = (value β us + β ^ us.length * top) / (value β dl + β ^ dl.length * two β d1 d0)
      ∧ value β r.1 = (value β us + β ^ us.length * top) % (value β dl + β ^ dl.length * two β d1 d0)
      ∧ r.1.length = dl.length + 2 ∧ r.2.length = i ∧ Limbs β r.1 ∧ Limbs β r.2 := by
  obtain ⟨norm, lt1⟩ := id hd
  have hβ : 0 < β := by omega
  have pos : 0 < β ^ dl.length := Nat.pow_pos hβ
  have vl := value_lt hl
  have dd_lt : two β d1 d0 < β * β := by
    have := Nat.mul_le_mul_right β lt1
    rw [Nat.succ_mul] at this
    simp only [two]; omega
  have hD : value β dl + β ^ dl.length * two β d1 d0 < β ^ dl.length * (β * β) := by
    have := Nat.mul_le_mul_left (β ^ dl.length) dd_lt
    rw [Nat.mul_succ] at this; omega
  have dd0 : 0 < two β d1 d0 := by
    have := Nat.mul_le_mul_right β norm
    have := Nat.mul_pos hβ hβ
    simp only [two]; grind
  have hD0 : 0 < value β dl + β ^ dl.length * two β d1 d0 := by have := Nat.mul_pos pos dd0; omega
  induction i generalizing us top with
  | zero =>
    simp only [byDigits]
    rw [Nat.pow_zero, Nat.one_mul] at lt
    have t : top < β * β := by
      apply Nat.lt_of_mul_lt_mul_left (a := β ^ dl.length)
      rw [h, Nat.zero_add] at lt; omega
    refine ⟨by rw [Nat.div_eq_of_lt lt]; rfl, ?_, by simp [h], rfl,
      Limbs.append.2 ⟨hu, Limbs.cons.2 ⟨Nat.mod_lt _ hβ, Limbs.cons.2 ⟨?_, .nil⟩⟩⟩, .nil⟩
    · rw [Nat.mod_eq_of_lt lt, value_append]
      simp only [value, Nat.mul_zero, Nat.add_zero, Nat.mod_add_div]
    · rw [Nat.div_lt_iff_lt_mul hβ]; exact t
  | succ i ih =>
    have split := number_split (β := β) (q := i) (L := dl.length) (us := us) (by omega) top
    have lw : ((us.drop i).take dl.length).length = dl.length := by simp; omega
    have lq : (us.take i).length = i := by simp; omega
    have vq := value_lt (hu.take i)
    rw [lq] at vq
    have hu0 : (us.drop i).getD dl.length 0 < β := by
      rw [List.getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
      exact hu _ (List.getElem_mem _)
    have posi : 0 < β ^ i := Nat.pow_pos hβ
    have step := digit_right (top := top) hd lt0 lw hl ((hu.drop i).take dl.length) hu0 (by
      apply Nat.lt_of_mul_lt_mul_left (a := β ^ i)
      rw [split, Nat.pow_succ, Nat.mul_assoc] at lt
      omega)
    simp only [byDigits, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero, List.drop_zero]
    simp only at step
    generalize digit β dl ((us.drop i).take dl.length) ((us.drop i).getD dl.length 0) top d1 d0 (reciprocal3by2 β d1 d0) = s at *
    obtain ⟨sq, sr, slt, sl, sm⟩ := step
    rw [split] at lt ⊢
    clear split
    generalize value β ((us.drop i).take dl.length) + β ^ dl.length * (top * β + (us.drop i).getD dl.length 0) = N at *
    generalize value β dl + β ^ dl.length * two β d1 d0 = D at *
    have nD := Nat.mod_lt N hD0
    have e := Nat.div_add_mod' N D
    have l' : (us.take i ++ s.2.1).length = i + dl.length := by simp [sl]; omega
    have new : value β (us.take i ++ s.2.1) + β ^ (us.take i ++ s.2.1).length * s.2.2 = value β (us.take i) + β ^ i * (N % D) := by
      rw [value_append, l', lq, Nat.pow_add, ← sr]; grind
    obtain ⟨q', r', c1, c2, c3, c4⟩ := ih (us := us.take i ++ s.2.1) (top := s.2.2) l' (Limbs.append.2 ⟨hu.take i, sm⟩) (by
      rw [new]
      have : β ^ i * (N % D + 1) ≤ β ^ i * D := Nat.mul_le_mul_left _ nD
      rw [Nat.mul_succ] at this; omega)
    generalize byDigits β false dl d1 d0 (reciprocal3by2 β d1 d0) i (us.take i ++ s.2.1) s.2.2 = more at *
    rw [new] at q' r'
    obtain ⟨o, o'⟩ := compose (D := D) (U := value β (us.take i) + β ^ i * N) (U2 := value β (us.take i) + β ^ i * (N % D)) (q := N / D) (S := β ^ i) (by
      have : β ^ i * N = β ^ i * (N / D * D) + β ^ i * (N % D) := by rw [← Nat.mul_add, e]
      rw [this]; grind) hD0
    refine ⟨?_, by rw [r', o'], c1, by simp [c2], c3, Limbs.append.2 ⟨c4, Limbs.cons.2 ⟨slt, .nil⟩⟩⟩
    rw [value_append, c2, q', sq, o]
    simp [value]

/-! ## The quotient alone -/

/-- **What a quotient is worth that's found without all of the divisor's limbs,** `q` of `u` by `D`, where `t` is the highest limb of what's left, `c` counts
the steps that left some out, and `E` is one above that limb: the quotient is no smaller than the right one; and what it's too large for is less than what
those steps left out, `c·E`. -/
def Near (D U q t c E : Nat) : Prop := U < (q + 1) * D ∧ q * D + t * E ≤ U + c * E

/-- So it's the right one, or one more; and the right one where `t` is at least `c`. -/
theorem Near.right {D U q t c E : Nat} (h : Near D U q t c E) (hc : c * E < D) : (q = U / D ∨ q = U / D + 1) ∧ (c ≤ t → q = U / D) := by
  obtain ⟨a, b⟩ := h
  have D0 : 0 < D := by omega
  have e := Nat.div_add_mod' U D
  have m := Nat.mod_lt U D0
  have lo : U / D ≤ q := by
    rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul D0]; exact a
  have hi : q ≤ U / D + 1 := by
    apply Nat.le_of_lt_add_one
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    rw [Nat.succ_mul, Nat.succ_mul]; omega
  refine ⟨by omega, fun h => ?_⟩
  have : c * E ≤ t * E := Nat.mul_le_mul_right _ h
  have : q ≤ U / D := by rw [Nat.le_div_iff_mul_le D0]; omega
  omega

/-- A step by `D'`, the divisor without its `δ`, and then a quotient of what's left. -/
theorem Near.compose {D D' δ N S P U Ulow U2 q2 q r t c E : Nat} (hD : D = δ + P * D') (hN : N = q * D' + r) (hU : U = Ulow + S * P * N)
    (hU2 : U2 = Ulow + S * P * r) (he : q * S * δ ≤ E) (h : Near D U2 q2 t c E) : Near D U (q2 + S * q) t (c + 1) E := by
  obtain ⟨a, b⟩ := h
  have key : U + q * S * δ = S * q * D + U2 := by subst hU hU2 hD hN; grind
  have x : (q2 + S * q + 1) * D = (q2 + 1) * D + S * q * D := by grind
  have y : (q2 + S * q) * D = q2 * D + S * q * D := by grind
  refine ⟨by rw [x]; omega, by rw [y, Nat.succ_mul]; omega⟩

/-- What's left is less than the divisor's multiple again. -/
theorem less_left {D D' δ S P Ulow r : Nat} (hD : D = δ + P * D') (hr : r < D') (hl : Ulow < S * P) : Ulow + S * P * r < S * D := by
  have a : S * P * (r + 1) ≤ S * P * D' := Nat.mul_le_mul_left _ hr
  have b : S * D = S * δ + S * P * D' := by rw [hD]; grind
  rw [Nat.mul_succ] at a
  omega

/-- Where what's left is the divisor itself, as far as it's looked at, the largest limbs there are will do. -/
theorem Near.largest {D D' δ S P U c E : Nat} (hD : D = δ + P * D') (h : S * P * D' ≤ U) (lt : U < S * D) (S0 : 0 < S) (he : S * δ ≤ E) (hc : 0 < c) :
    Near D U (S - 1) 0 c E := by
  have a : (S - 1) * D + D = S * D := by rw [← Nat.succ_mul]; congr 1; omega
  have b : S * D = S * δ + S * P * D' := by rw [hD]; grind
  have e : E ≤ c * E := Nat.le_mul_of_pos_left _ hc
  exact ⟨by rw [Nat.sub_add_cancel S0]; exact lt, by omega⟩

/-- **`by_digits` with `CUT`** finds a quotient alone that's near. The number and the divisor may have been longer, by limbs that are left out from the
beginning: `α` and `δ0` below `P0`; then the quotient has fewer limbs than the divisor. -/
theorem byDigits_cut {β d1 d0 P0 α δ0 : Nat} {dl : List Nat} (hd : Top β d1) (lt0 : d0 < β) (hl : Limbs β dl) (hα : α < P0) (hδ0 : δ0 < P0) (i : Nat)
    {us : List Nat} {top : Nat} (hP : P0 = 1 ∨ i ≤ dl.length + 1) (h : us.length = i + dl.length) (hu : Limbs β us)
    (lt : α + P0 * (value β us + β ^ us.length * top) < β ^ i * (δ0 + P0 * (value β dl + β ^ dl.length * two β d1 d0))) :
    let r := byDigits β true dl d1 d0 (reciprocal3by2 β d1 d0) i us top
    Near (δ0 + P0 * (value β dl + β ^ dl.length * two β d1 d0)) (α + P0 * (value β us + β ^ us.length * top)) (value β r.2)
        (r.1.getD (dl.length + 1) 0) i (P0 * β ^ (dl.length + 1))
      ∧ r.1.length = dl.length + 2 ∧ r.2.length = i ∧ Limbs β r.2 := by
  obtain ⟨norm, lt1⟩ := id hd
  have hβ : 0 < β := by omega
  have hP0 : 0 < P0 := by omega
  have pos : 0 < β ^ dl.length := Nat.pow_pos hβ
  have vl := value_lt hl
  have dd0 : 0 < two β d1 d0 := by
    have := Nat.mul_le_mul_right β norm
    have := Nat.mul_pos hβ hβ
    simp only [two]; grind
  induction i generalizing us top with
  | zero =>
    simp only [byDigits]
    rw [Nat.pow_zero, Nat.one_mul] at lt
    refine ⟨⟨?_, ?_⟩, by simp [h], rfl, .nil⟩
    · simp only [value, Nat.zero_add, Nat.one_mul]; exact lt
    · have g : (us ++ [top % β, top / β]).getD (dl.length + 1) 0 = top / β := by
        rw [List.getD, List.getElem?_append_right (by omega)]; simp [h]
      rw [g, h]
      simp only [value, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.pow_succ]
      have := Nat.mul_le_mul_left P0 (Nat.mul_le_mul_left (β ^ dl.length) (Nat.mul_div_le top β))
      have e : top / β * (P0 * (β ^ dl.length * β)) = P0 * (β ^ dl.length * (β * (top / β))) := by grind
      rw [e, Nat.mul_add]; omega
  | succ i ih =>
    have hp : dl.length - i ≤ dl.length := Nat.sub_le _ _
    simp only [byDigits, ite_true, Bool.true_and]
    have hpn : (P0 = 1 ∧ dl.length - i = 0) ∨ i + 1 + (dl.length - i) = dl.length + 1 := by omega
    generalize dl.length - i = p at *
    have lL : (dl.drop p).length = dl.length - p := by simp
    -- the divisor's limbs that are looked at, and the others
    have dsplit := value_take_drop (β := β) dl p
    have ltake : (dl.take p).length = p := by simp; omega
    have vδ := value_lt (hl.take p)
    rw [ltake] at dsplit vδ
    have hlow := hl.drop p
    have vlow := value_lt hlow
    rw [lL] at vlow
    generalize hδ : value β (dl.take p) = δ at *
    have hD : δ0 + P0 * (value β dl + β ^ dl.length * two β d1 d0)
        = δ0 + P0 * δ + β ^ p * P0 * (value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0) := by
      have : β ^ dl.length = β ^ p * β ^ (dl.length - p) := by rw [← Nat.pow_add]; congr 1; omega
      rw [dsplit, this]; grind
    have hδ' : δ0 + P0 * δ < β ^ p * P0 := by
      have : P0 * (δ + 1) ≤ P0 * β ^ p := Nat.mul_le_mul_left _ vδ
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm (β ^ p)]; omega
    -- and what isn't looked at counts for less than one of the highest limb
    have out {q : Nat} (hq : q < β) : q * β ^ i * (δ0 + P0 * δ) ≤ P0 * β ^ (dl.length + 1) := by
      rcases hpn with ⟨z, z'⟩ | z
      · subst z; subst z'
        have : δ = 0 := by simpa using vδ
        subst this
        have : δ0 = 0 := by omega
        subst this; simp
      · have a : q * β ^ i ≤ β ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm (β ^ i)]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
        have b := Nat.mul_le_mul a (Nat.le_of_lt hδ')
        have c : β ^ (i + 1) * (β ^ p * P0) = P0 * β ^ (dl.length + 1) := by rw [← z, Nat.pow_add β (i + 1) p]; grind
        rw [← c]; exact b
    -- the number's limbs
    have lus : us.length = i + p + (dl.length - p) + 1 := by omega
    have split := number_split (β := β) lus top
    have lw : ((us.drop (i + p)).take (dl.length - p)).length = dl.length - p := by simp; omega
    have lq : (us.take (i + p)).length = i + p := by simp; omega
    have vq := value_lt (hu.take (i + p))
    rw [lq, Nat.pow_add] at vq
    have hw := hu.drop (i + p)
    have lwin : (us.drop (i + p)).length = dl.length - p + 1 := by simp; omega
    have hu0 : (us.drop (i + p)).getD (dl.length - p) 0 < β := by
      rw [List.getD, List.getElem?_eq_getElem (by omega)]
      exact hw _ (List.getElem_mem _)
    -- the window without its lowest limb
    have shifted := value_ends (β := β) lwin
    have first : (us.drop (i + p)).getD 0 0 < β := by
      rw [List.getD, List.getElem?_eq_getElem (by omega)]
      exact hw _ (List.getElem_mem _)
    have l1 : ((us.drop (i + p)).drop 1).length = (dl.drop p).length := by rw [List.length_drop, lwin, lL]; omega
    have order := cmpMag_same l1 (hw.drop 1) hlow
    have v1 := value_lt (hw.drop 1)
    rw [l1, lL] at v1
    rw [lL]
    -- the two highest limbs are at most the divisor's
    have top_le : top ≤ two β d1 d0 := by
      apply Nat.le_of_lt_add_one
      apply Nat.lt_of_mul_lt_mul_left (a := β ^ dl.length)
      apply Nat.lt_of_mul_lt_mul_left (a := β ^ (i + 1))
      apply Nat.lt_of_mul_lt_mul_left (a := P0)
      have e : β ^ us.length * top = β ^ (i + 1) * (β ^ dl.length * top) := by rw [← Nat.mul_assoc, ← Nat.pow_add, h]
      have g : δ0 + P0 * (value β dl + β ^ dl.length * two β d1 d0) ≤ P0 * (β ^ dl.length * (two β d1 d0 + 1)) := by
        have : P0 * (value β dl + β ^ dl.length * two β d1 d0 + 1) ≤ P0 * (β ^ dl.length * (two β d1 d0 + 1)) := by
          apply Nat.mul_le_mul_left; rw [Nat.mul_succ]; omega
        rw [Nat.mul_succ] at this; omega
      have g := Nat.mul_le_mul_left (β ^ (i + 1)) g
      rw [e, Nat.mul_add] at lt
      have x : P0 * (β ^ (i + 1) * (β ^ dl.length * (two β d1 d0 + 1))) = β ^ (i + 1) * (P0 * (β ^ dl.length * (two β d1 d0 + 1))) := by grind
      rw [x]; omega
    generalize value β ((us.drop (i + p)).drop 1) = V at *
    generalize (us.drop (i + p)).getD 0 0 = w0 at *
    by_cases fill : two β d1 d0 ≤ top ∧ value β (dl.drop p) ≤ V
    · -- the largest limbs
      have c : (decide (two β d1 d0 ≤ top) && (cmpMag ((us.drop (i + p)).drop 1) (dl.drop p)).isGE) = true := by
        rw [order]; simp [fill.1, Nat.isGE_compare, fill.2]
      simp only [c, ite_true]
      have mx := value_max hβ (i + 1)
      have big : β ^ (i + 1) * (β ^ p * P0) * (value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0) ≤ α + P0 * (value β us + β ^ us.length * top) := by
        rw [split, Nat.pow_succ, Nat.pow_add β i p]
        have a : β * (value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0)
            ≤ value β ((us.drop (i + p)).take (dl.length - p)) + β ^ (dl.length - p) * (top * β + (us.drop (i + p)).getD (dl.length - p) 0) := by
          have x : β * value β (dl.drop p) ≤ β * V := Nat.mul_le_mul_left _ fill.2
          have y : β * (β ^ (dl.length - p) * two β d1 d0) ≤ β * (β ^ (dl.length - p) * top) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fill.1)
          have z : β ^ (dl.length - p) * (top * β) = β * (β ^ (dl.length - p) * top) := by grind
          rw [Nat.mul_add, Nat.mul_add, z]; omega
        have b := Nat.mul_le_mul_left P0 (Nat.mul_le_mul_left (β ^ i * β ^ p) a)
        have e : β ^ i * β * (β ^ p * P0) * (value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0)
            = P0 * (β ^ i * β ^ p * (β * (value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0))) := by grind
        rw [e, Nat.mul_add P0]; omega
      have he : β ^ (i + 1) * (δ0 + P0 * δ) ≤ P0 * β ^ (dl.length + 1) := by
        rcases hpn with ⟨z, z'⟩ | z
        · subst z; subst z'
          have : δ = 0 := by simpa using vδ
          subst this
          have : δ0 = 0 := by omega
          subst this; simp
        · have b := Nat.mul_le_mul_left (β ^ (i + 1)) (Nat.le_of_lt hδ')
          have c : β ^ (i + 1) * (β ^ p * P0) = P0 * β ^ (dl.length + 1) := by rw [← z, Nat.pow_add β (i + 1) p]; grind
          rw [← c]; exact b
      have near := Near.largest (c := i + 1) (E := P0 * β ^ (dl.length + 1)) hD big lt (Nat.pow_pos hβ) he (Nat.succ_pos i)
      have ltk : (us.take (dl.length + 1)).length = dl.length + 1 := by simp; omega
      refine ⟨?_, by simp [ltk], by simp, .max hβ _⟩
      have g : (us.take (dl.length + 1) ++ [0]).getD (dl.length + 1) 0 = 0 := by
        rw [List.getD, List.getElem?_append_right (by omega), ltk, Nat.sub_self]; rfl
      rw [g]
      have : value β (List.replicate (i + 1) (β - 1)) = β ^ (i + 1) - 1 := by omega
      rw [this]; exact near
    · -- a step
      have c : (decide (two β d1 d0 ≤ top) && (cmpMag ((us.drop (i + p)).drop 1) (dl.drop p)).isGE) = false := by
        rw [order]
        by_cases g : two β d1 d0 ≤ top
        · rw [Nat.compare_eq_lt.2 (Nat.lt_of_not_le fun k => fill ⟨g, k⟩)]; simp
        · simp [g]
      simp only [c, Bool.false_eq_true, ite_false]
      have small : value β ((us.drop (i + p)).take (dl.length - p)) + β ^ (dl.length - p) * (top * β + (us.drop (i + p)).getD (dl.length - p) 0)
          < β * (value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0) := by
        have z : β ^ (dl.length - p) * (top * β) = β * (β ^ (dl.length - p) * top) := by grind
        rw [Nat.mul_add, Nat.mul_add, z]
        by_cases g : two β d1 d0 ≤ top
        · have v : V < value β (dl.drop p) := by
            apply Nat.lt_of_not_le; exact fun k => fill ⟨g, k⟩
          have e : top = two β d1 d0 := by omega
          have := Nat.mul_le_mul_left β v
          rw [Nat.mul_succ] at this
          rw [e]; omega
        · have g : top + 1 ≤ two β d1 d0 := by omega
          have a := Nat.mul_le_mul_left β (Nat.mul_le_mul_left (β ^ (dl.length - p)) g)
          have b := Nat.mul_le_mul_left β v1
          rw [Nat.mul_succ] at a b
          rw [Nat.mul_add] at a
          omega
      have step := digit_right (top := top) hd lt0 (lw.trans lL.symm) hlow (hw.take (dl.length - p)) hu0 (by rw [lL]; exact small)
      simp only at step
      rw [lL] at step
      clear small order shifted c fill
      generalize digit β (dl.drop p) ((us.drop (i + p)).take (dl.length - p)) ((us.drop (i + p)).getD (dl.length - p) 0) top d1 d0
        (reciprocal3by2 β d1 d0) = s at *
      obtain ⟨sq, sr, slt, sl, sm⟩ := step
      have D'0 : 0 < value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0 := by
        have := Nat.mul_pos (Nat.pow_pos hβ (n := dl.length - p)) dd0; omega
      rw [split] at lt ⊢
      clear split
      generalize value β ((us.drop (i + p)).take (dl.length - p)) + β ^ (dl.length - p) * (top * β + (us.drop (i + p)).getD (dl.length - p) 0) = N at *
      generalize value β (dl.drop p) + β ^ (dl.length - p) * two β d1 d0 = D' at *
      generalize value β dl + β ^ dl.length * two β d1 d0 = D at *
      have nD := Nat.mod_lt N D'0
      have e := Nat.div_add_mod' N D'
      have l' : (us.take (i + p) ++ s.2.1).length = i + dl.length := by simp [sl]; omega
      have new : value β (us.take (i + p) ++ s.2.1) + β ^ (us.take (i + p) ++ s.2.1).length * s.2.2
          = value β (us.take (i + p)) + β ^ i * β ^ p * (N % D') := by
        have : β ^ (i + dl.length) = β ^ i * β ^ p * β ^ (dl.length - p) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [value_append, l', lq, this, Nat.pow_add, ← sr]; grind
      have low' : α + P0 * value β (us.take (i + p)) < β ^ i * (β ^ p * P0) := by
        have a : P0 * (value β (us.take (i + p)) + 1) ≤ P0 * (β ^ i * β ^ p) := Nat.mul_le_mul_left _ vq
        have b : β ^ i * (β ^ p * P0) = P0 * (β ^ i * β ^ p) := by grind
        rw [Nat.mul_succ] at a
        rw [b]; omega
      have new' : α + P0 * (value β (us.take (i + p)) + β ^ i * β ^ p * (N % D'))
          = α + P0 * value β (us.take (i + p)) + β ^ i * (β ^ p * P0) * (N % D') := by grind
      obtain ⟨near, c1, c2, c4⟩ := ih (us := us.take (i + p) ++ s.2.1) (top := s.2.2) (by omega) l' (Limbs.append.2 ⟨hu.take _, sm⟩) (by
        rw [new, new']; exact less_left hD nD low')
      generalize byDigits β true dl d1 d0 (reciprocal3by2 β d1 d0) i (us.take (i + p) ++ s.2.1) s.2.2 = more at *
      rw [new, new'] at near
      refine ⟨?_, c1, by simp [c2], Limbs.append.2 ⟨c4, Limbs.cons.2 ⟨slt, .nil⟩⟩⟩
      have : value β (more.2 ++ [s.1]) = value β more.2 + β ^ i * (N / D') := by rw [value_append, c2, sq]; simp [value]
      rw [this, Nat.pow_add]
      refine Near.compose hD e.symm (by grind) rfl ?_ near
      rw [← sq]
      exact out slt

end BigNumbers

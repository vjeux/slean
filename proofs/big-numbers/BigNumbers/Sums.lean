import BigNumbers.Limbs

/-!
# Sums and differences

Limb by limb and carry by carry, as `mag.rs` has them. A function that writes into one of its operands (`row_to`) computes what the one beside it
does (`row`), so that both have one model here. `row` takes the limbs in turns of 4 and of 16, and what's left by these one at a time:
`rowAsWritten_eq` says that this is the loop over all of them.

| here | in the code | as read |
|---|---|---|
| `norm` | `engines/slean-base/src/mag.rs` `norm` | `a6cf467e` |
| `norm` | `engines/slean-base/src/mag.rs` `trim` | `4e81c00d` |
| what `f` says are the limbs | `engines/slean-base/src/mag.rs` `made` | `33c53e66` |
| `row`, `rowAsWritten` | `engines/slean-base/src/mag.rs` `row` | `48421ca8` |
| `row`, `rowAsWritten` | `engines/slean-base/src/mag.rs` `row_to` | `dcb2ea7e` |
| `rowInTurns` | `engines/slean-base/src/mag.rs` `turns` | `5a048d8a` |
| `rowInTurns` | `engines/slean-base/src/mag.rs` `turns_to` | `db60c721` |
| `rowUp` | `engines/slean-base/src/mag.rs` `row_up` | `690663da` |
| `rowUp` | `engines/slean-base/src/mag.rs` `row_up_to` | `ffb28698` |
| `sum` | `engines/slean-base/src/mag.rs` `sum` | `c4c73974` |
| `sum` | `engines/slean-base/src/mag.rs` `add_to` | `d1fba2d2` |
| `difference` | `engines/slean-base/src/mag.rs` `difference` | `dc5c4131` |
| `difference` | `engines/slean-base/src/mag.rs` `sub_from` | `afa64c0f` |
| `negate` | `engines/slean-base/src/mag.rs` `negate` | `6088a11a` |
| `addMag` | `engines/slean-base/src/mag.rs` `add_mag_into` | `ee2c6dd7` |
| `addMag` | `engines/slean-base/src/mag.rs` `add_mag` | `1721b3cf` |
| `subMag` | `engines/slean-base/src/mag.rs` `sub_mag_into` | `858e6fc3` |
| `trySubMag` | `engines/slean-base/src/mag.rs` `try_sub_mag_into` | `bbdefdbc` |
| `subMag` | `engines/slean-base/src/mag.rs` `sub_mag` | `6b8cca54` |
| `subTo` | `engines/slean-base/src/mag.rs` `sub_to` | `564891e0` |
-/

namespace BigNumbers

/-- `u64::carrying_add`: the sum's limb, and whether it passed `β`. -/
def carryingAdd (β x y : Nat) (c : Bool) : Nat × Bool := ((x + y + c.toNat) % β, decide (β ≤ x + y + c.toNat))

/-- `u64::borrowing_sub`: the difference's limb, and whether it was below 0. -/
def borrowingSub (β x y : Nat) (c : Bool) : Nat × Bool := ((β + x - y - c.toNat) % β, decide (x < y + c.toNat))

/-- The loop over limbs: what goes above one goes into the next one's step. -/
def row (step : Nat → Nat → Bool → Nat × Bool) : Bool → List Nat → List Nat → List Nat × Bool
  | c, x :: xs, y :: ys =>
    let s := step x y c
    let rest := row step s.2 xs ys
    (s.1 :: rest.1, rest.2)
  | c, _, _ => ([], c)

/-- However the limbs are cut into pieces, the loop over one piece after the other is the loop over all. -/
theorem row_append (step : Nat → Nat → Bool → Nat × Bool) (c : Bool) (xs ys xs' ys' : List Nat) (h : xs.length = ys.length) :
    row step c (xs ++ xs') (ys ++ ys')
      = ((row step c xs ys).1 ++ (row step (row step c xs ys).2 xs' ys').1, (row step (row step c xs ys).2 xs' ys').2) := by
  induction xs generalizing c ys with
  | nil => cases ys with
    | nil => simp [row]
    | cons y ys => simp at h
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => simp only [List.cons_append, row, ih _ ys (by simpa using h)]

/-- `turns`: so many limbs one at a time that whole turns of `t` are left, and then `t` at a time. -/
def turnsOf (step : Nat → Nat → Bool → Nat × Bool) (t : Nat) : (n : Nat) → Bool → List Nat → List Nat → List Nat × Bool
  | 0, c, _, _ => ([], c)
  | n + 1, c, xs, ys =>
    let s := row step c (xs.take t) (ys.take t)
    let rest := turnsOf step t n s.2 (xs.drop t) (ys.drop t)
    (s.1 ++ rest.1, rest.2)

def rowInTurns (step : Nat → Nat → Bool → Nat × Bool) (t : Nat) (c : Bool) (xs ys : List Nat) : List Nat × Bool :=
  let k := xs.length % t
  let s := row step c (xs.take k) (ys.take k)
  let rest := turnsOf step t (xs.length / t) s.2 (xs.drop k) (ys.drop k)
  (s.1 ++ rest.1, rest.2)

/-- `row` as it's written: what's left by turns of 16, in turns of 4, and then these. -/
def rowAsWritten (step : Nat → Nat → Bool → Nat × Bool) (c : Bool) (xs ys : List Nat) : List Nat × Bool :=
  let k := xs.length % 16
  let s := rowInTurns step 4 c (xs.take k) (ys.take k)
  let rest := rowInTurns step 16 s.2 (xs.drop k) (ys.drop k)
  (s.1 ++ rest.1, rest.2)

theorem row_cut (step : Nat → Nat → Bool → Nat × Bool) (k : Nat) (c : Bool) (xs ys : List Nat) (h : xs.length = ys.length) :
    row step c xs ys = ((row step c (xs.take k) (ys.take k)).1 ++ (row step (row step c (xs.take k) (ys.take k)).2 (xs.drop k) (ys.drop k)).1,
      (row step (row step c (xs.take k) (ys.take k)).2 (xs.drop k) (ys.drop k)).2) := by
  have := row_append step c (xs.take k) (ys.take k) (xs.drop k) (ys.drop k) (by simp [h])
  rwa [List.take_append_drop, List.take_append_drop] at this

theorem turnsOf_eq (step : Nat → Nat → Bool → Nat × Bool) (t n : Nat) (c : Bool) (xs ys : List Nat) (h : xs.length = ys.length) (whole : xs.length = t * n) :
    turnsOf step t n c xs ys = row step c xs ys := by
  induction n generalizing c xs ys with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.1 (by simpa using whole)
    subst this
    rfl
  | succ n ih =>
    simp only [turnsOf]
    rw [ih _ _ _ (by simp [h]) (by rw [List.length_drop, whole, Nat.mul_succ]; omega)]
    exact (row_cut step t c xs ys h).symm

theorem rowInTurns_eq (step : Nat → Nat → Bool → Nat × Bool) (t : Nat) (c : Bool) (xs ys : List Nat) (h : xs.length = ys.length) :
    rowInTurns step t c xs ys = row step c xs ys := by
  have := Nat.div_add_mod xs.length t
  simp only [rowInTurns]
  rw [turnsOf_eq _ _ _ _ _ _ (by simp [h]) (by rw [List.length_drop]; omega)]
  exact (row_cut step _ c xs ys h).symm

/-- **The loop as it's written is the loop over all limbs.** -/
theorem rowAsWritten_eq (step : Nat → Nat → Bool → Nat × Bool) (c : Bool) (xs ys : List Nat) (h : xs.length = ys.length) :
    rowAsWritten step c xs ys = row step c xs ys := by
  simp only [rowAsWritten]
  rw [rowInTurns_eq _ _ _ _ _ (by simp [h]), rowInTurns_eq _ _ _ _ _ (by simp [h])]
  exact (row_cut step _ c xs ys h).symm

/-- `row_up`: `step` with 1 for as long as something goes above, and the limbs past that as they are. -/
def rowUp (step : Nat → Nat → Bool → Nat × Bool) : Bool → List Nat → List Nat × Bool
  | true, x :: xs =>
    let s := step x 1 false
    let rest := rowUp step s.2 xs
    (s.1 :: rest.1, rest.2)
  | c, xs => (xs, c)

/-- `sum` and `add_to`: for a `b` no longer than `a`. -/
def sum (β : Nat) (a b : List Nat) : List Nat × Bool :=
  let low := row (carryingAdd β) false (a.take b.length) b
  let high := rowUp (carryingAdd β) low.2 (a.drop b.length)
  (low.1 ++ high.1, high.2)

/-- `difference` and `sub_from`: for a `b` no longer than `a`. -/
def difference (β : Nat) (a b : List Nat) : List Nat × Bool :=
  let low := row (borrowingSub β) false (a.take b.length) b
  let high := rowUp (borrowingSub β) low.2 (a.drop b.length)
  (low.1 ++ high.1, high.2)

theorem add_step {β x y : Nat} (c : Bool) (hx : x < β) (hy : y < β) :
    (carryingAdd β x y c).1 + β * (carryingAdd β x y c).2.toNat = x + y + c.toNat ∧ (carryingAdd β x y c).1 < β := by
  have hc := c.toNat_le
  simp only [carryingAdd]
  by_cases h : β ≤ x + y + c.toNat
  · have : (x + y + c.toNat) % β = x + y + c.toNat - β := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_true, Bool.toNat_true, this]
    omega
  · simp only [h, decide_false, Bool.toNat_false, Nat.mod_eq_of_lt (Nat.lt_of_not_le h)]
    omega

theorem sub_step {β x y : Nat} (c : Bool) (hx : x < β) (hy : y < β) :
    (borrowingSub β x y c).1 + y + c.toNat = x + β * (borrowingSub β x y c).2.toNat ∧ (borrowingSub β x y c).1 < β := by
  have hc := c.toNat_le
  simp only [borrowingSub]
  by_cases h : x < y + c.toNat
  · have : (β + x - y - c.toNat) % β = β + x - y - c.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [h, decide_true, Bool.toNat_true, this]
    omega
  · have : (β + x - y - c.toNat) % β = x - y - c.toNat := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [h, decide_false, Bool.toNat_false, this]
    omega

theorem row_add {β : Nat} {xs ys : List Nat} (c : Bool) (h : xs.length = ys.length) (hx : Limbs β xs) (hy : Limbs β ys) :
    value β (row (carryingAdd β) c xs ys).1 + β ^ xs.length * (row (carryingAdd β) c xs ys).2.toNat = value β xs + value β ys + c.toNat
      ∧ (row (carryingAdd β) c xs ys).1.length = xs.length ∧ Limbs β (row (carryingAdd β) c xs ys).1 := by
  induction xs generalizing c ys with
  | nil => cases ys <;> simp_all [row, value, Limbs.nil]
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := Limbs.cons.1 hx
      obtain ⟨hy, hys⟩ := Limbs.cons.1 hy
      obtain ⟨e, l⟩ := add_step c hx hy
      obtain ⟨v, n, s⟩ := ih (carryingAdd β x y c).2 (by simpa using h) hxs hys
      refine ⟨?_, by simp [row, n], Limbs.cons.2 ⟨l, s⟩⟩
      simp only [row, value, List.length_cons, Nat.pow_succ]
      generalize carryingAdd β x y c = one at *
      generalize row (carryingAdd β) one.2 xs ys = rest at *
      grind

theorem row_sub {β : Nat} {xs ys : List Nat} (c : Bool) (h : xs.length = ys.length) (hx : Limbs β xs) (hy : Limbs β ys) :
    value β (row (borrowingSub β) c xs ys).1 + value β ys + c.toNat = value β xs + β ^ xs.length * (row (borrowingSub β) c xs ys).2.toNat
      ∧ (row (borrowingSub β) c xs ys).1.length = xs.length ∧ Limbs β (row (borrowingSub β) c xs ys).1 := by
  induction xs generalizing c ys with
  | nil => cases ys <;> simp_all [row, value, Limbs.nil]
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := Limbs.cons.1 hx
      obtain ⟨hy, hys⟩ := Limbs.cons.1 hy
      obtain ⟨e, l⟩ := sub_step c hx hy
      obtain ⟨v, n, s⟩ := ih (borrowingSub β x y c).2 (by simpa using h) hxs hys
      refine ⟨?_, by simp [row, n], Limbs.cons.2 ⟨l, s⟩⟩
      simp only [row, value, List.length_cons, Nat.pow_succ]
      generalize borrowingSub β x y c = one at *
      generalize row (borrowingSub β) one.2 xs ys = rest at *
      grind

theorem rowUp_add {β : Nat} (hβ : 1 < β) {xs : List Nat} (c : Bool) (hx : Limbs β xs) :
    value β (rowUp (carryingAdd β) c xs).1 + β ^ xs.length * (rowUp (carryingAdd β) c xs).2.toNat = value β xs + c.toNat
      ∧ (rowUp (carryingAdd β) c xs).1.length = xs.length ∧ Limbs β (rowUp (carryingAdd β) c xs).1 := by
  induction xs generalizing c with
  | nil => cases c <;> simp [rowUp, value, Limbs.nil]
  | cons x xs ih => cases c with
    | false => simp [rowUp, hx]
    | true =>
      obtain ⟨hx, hxs⟩ := Limbs.cons.1 hx
      obtain ⟨e, l⟩ := add_step (y := 1) false hx hβ
      obtain ⟨v, n, s⟩ := ih (carryingAdd β x 1 false).2 hxs
      refine ⟨?_, by simp [rowUp, n], Limbs.cons.2 ⟨l, s⟩⟩
      simp only [rowUp, value, List.length_cons, Nat.pow_succ, Bool.toNat_true, Bool.toNat_false] at e ⊢
      generalize carryingAdd β x 1 false = one at *
      generalize rowUp (carryingAdd β) one.2 xs = rest at *
      grind

theorem rowUp_sub {β : Nat} (hβ : 1 < β) {xs : List Nat} (c : Bool) (hx : Limbs β xs) :
    value β (rowUp (borrowingSub β) c xs).1 + c.toNat = value β xs + β ^ xs.length * (rowUp (borrowingSub β) c xs).2.toNat
      ∧ (rowUp (borrowingSub β) c xs).1.length = xs.length ∧ Limbs β (rowUp (borrowingSub β) c xs).1 := by
  induction xs generalizing c with
  | nil => cases c <;> simp [rowUp, value, Limbs.nil]
  | cons x xs ih => cases c with
    | false => simp [rowUp, hx]
    | true =>
      obtain ⟨hx, hxs⟩ := Limbs.cons.1 hx
      obtain ⟨e, l⟩ := sub_step (y := 1) false hx hβ
      obtain ⟨v, n, s⟩ := ih (borrowingSub β x 1 false).2 hxs
      refine ⟨?_, by simp [rowUp, n], Limbs.cons.2 ⟨l, s⟩⟩
      simp only [rowUp, value, List.length_cons, Nat.pow_succ, Bool.toNat_true, Bool.toNat_false] at e ⊢
      generalize borrowingSub β x 1 false = one at *
      generalize rowUp (borrowingSub β) one.2 xs = rest at *
      grind

/-- **`sum` and `add_to`:** the limbs and the carry above them are both numbers together. -/
theorem sum_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs β a) (hb : Limbs β b) :
    value β (sum β a b).1 + β ^ a.length * (sum β a b).2.toNat = value β a + value β b
      ∧ (sum β a b).1.length = a.length ∧ Limbs β (sum β a b).1 := by
  obtain ⟨v, n, s⟩ := row_add false (by simp; omega) (ha.take b.length) hb
  obtain ⟨v', n', s'⟩ := rowUp_add hβ (row (carryingAdd β) false (a.take b.length) b).2 (ha.drop b.length)
  have cut := value_take_drop (β := β) a b.length
  have la : (a.take b.length).length = b.length := by simp; omega
  have ld : (a.drop b.length).length = a.length - b.length := by simp
  simp only [sum]
  refine ⟨?_, by simp [n, n']; omega, Limbs.append.2 ⟨s, s'⟩⟩
  rw [value_append, n, la]
  rw [la] at v cut
  have e : β ^ a.length = β ^ b.length * β ^ (a.length - b.length) := by rw [← Nat.pow_add]; congr 1; omega
  rw [ld] at v'
  rw [e]
  generalize row (carryingAdd β) false (a.take b.length) b = low at *
  generalize rowUp (carryingAdd β) low.2 (a.drop b.length) = high at *
  simp only [Bool.toNat_false, Nat.add_zero] at v
  grind

/-- **`difference` and `sub_from`:** the limbs are the first number less the second one, and `β^n` more where that's below 0. -/
theorem difference_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs β a) (hb : Limbs β b) :
    value β (difference β a b).1 + value β b = value β a + β ^ a.length * (difference β a b).2.toNat
      ∧ (difference β a b).1.length = a.length ∧ Limbs β (difference β a b).1 := by
  obtain ⟨v, n, s⟩ := row_sub false (by simp; omega) (ha.take b.length) hb
  obtain ⟨v', n', s'⟩ := rowUp_sub hβ (row (borrowingSub β) false (a.take b.length) b).2 (ha.drop b.length)
  have cut := value_take_drop (β := β) a b.length
  have la : (a.take b.length).length = b.length := by simp; omega
  have ld : (a.drop b.length).length = a.length - b.length := by simp
  simp only [difference]
  refine ⟨?_, by simp [n, n']; omega, Limbs.append.2 ⟨s, s'⟩⟩
  rw [value_append, n, la]
  rw [la] at v cut
  have e : β ^ a.length = β ^ b.length * β ^ (a.length - b.length) := by rw [← Nat.pow_add]; congr 1; omega
  rw [ld] at v'
  rw [e]
  generalize row (borrowingSub β) false (a.take b.length) b = low at *
  generalize rowUp (borrowingSub β) low.2 (a.drop b.length) = high at *
  simp only [Bool.toNat_false, Nat.add_zero] at v
  grind

/-- What the borrow says: whether the first number is below the second one. -/
theorem difference_borrow {β : Nat} (hβ : 1 < β) {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs β a) (hb : Limbs β b) :
    ((difference β a b).2 = true ↔ value β a < value β b) := by
  obtain ⟨v, n, s⟩ := difference_right hβ h ha hb
  have l := value_lt s
  have lb := value_lt hb
  rw [n] at l
  have : β ^ b.length ≤ β ^ a.length := Nat.pow_le_pow_right (by omega) h
  cases hc : (difference β a b).2 <;> simp only [hc, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero] at v
  · simp; omega
  · simp; omega

/-- `add_mag_into`: the longer number first, and the carry as a limb of its own. -/
def addMag (β : Nat) (a b : List Nat) : List Nat :=
  let (a, b) := if b.length ≤ a.length then (a, b) else (b, a)
  let s := sum β a b
  if s.2 then s.1 ++ [1] else s.1

/-- **`add_mag` is the sum.** -/
theorem addMag_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) :
    value β (addMag β a b) = value β a + value β b ∧ Limbs β (addMag β a b) := by
  have one {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs β a) (hb : Limbs β b) :
      value β (if (sum β a b).2 then (sum β a b).1 ++ [1] else (sum β a b).1) = value β a + value β b
        ∧ Limbs β (if (sum β a b).2 then (sum β a b).1 ++ [1] else (sum β a b).1) := by
    obtain ⟨v, n, s⟩ := sum_right hβ h ha hb
    cases hc : (sum β a b).2 <;> simp only [hc, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at v
    · simpa using ⟨v, s⟩
    · simp only [ite_true, value_append, n]
      exact ⟨by simp only [value]; omega, Limbs.append.2 ⟨s, Limbs.cons.2 ⟨hβ, .nil⟩⟩⟩
  simp only [addMag]
  by_cases h : b.length ≤ a.length
  · simp only [h, ite_true]
    exact one h ha hb
  · simp only [h, ite_false]
    rw [Nat.add_comm]
    exact one (by omega) hb ha

/-- And of two numbers without zeros above, one without: a long sum stays in its object as it was written. -/
theorem addMag_normal {β : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) (na : Normal a) (nb : Normal b) :
    Normal (addMag β a b) := by
  have one {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs β a) (hb : Limbs β b) (na : Normal a) :
      Normal (if (sum β a b).2 then (sum β a b).1 ++ [1] else (sum β a b).1) := by
    obtain ⟨v, n, s⟩ := sum_right hβ h ha hb
    split
    · simp [Normal]
    · rename_i hc
      simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
      by_cases e : a = []
      · subst e
        rw [List.eq_nil_of_length_eq_zero n]
        simp [Normal]
      · apply Normal.of_le_value s
        have := na.le_value (β := β) e
        rw [n]
        omega
  simp only [addMag]
  by_cases h : b.length ≤ a.length
  · simp only [h, ite_true]
    exact one h ha hb na
  · simp only [h, ite_false]
    exact one (by omega) hb ha nb

/-- `sub_mag_into`: for an `a` that's at least `b`. -/
def subMag (β : Nat) (a b : List Nat) : List Nat := norm (difference β a b).1

/-- `sub_to`: the difference in the place of the number that's taken away, whose limbs the step has first, then. -/
def subTo (β : Nat) (a r : List Nat) : List Nat := norm (row (fun r a c => borrowingSub β a r c) false r a).1

theorem row_flip (step : Nat → Nat → Bool → Nat × Bool) (c : Bool) (xs ys : List Nat) : row (fun x y c => step y x c) c xs ys = row step c ys xs := by
  induction xs generalizing c ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => simp only [row, ih]

/-- **`sub_to` is the difference,** for a number as long as the one that it's taken from and no greater. -/
theorem subTo_right {β : Nat} {a r : List Nat} (h : r.length = a.length) (le : value β r ≤ value β a) (ha : Limbs β a) (hr : Limbs β r) :
    value β (subTo β a r) = value β a - value β r ∧ Limbs β (subTo β a r) ∧ Normal (subTo β a r) := by
  rw [subTo, row_flip (borrowingSub β)]
  obtain ⟨v, n, s⟩ := row_sub false h.symm ha hr
  have lt := value_lt s
  rw [n] at lt
  refine ⟨?_, s.norm, norm_normal _⟩
  rw [value_norm]
  generalize row (borrowingSub β) false a r = d at *
  cases c : d.2
  · rw [c] at v; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v; omega
  · rw [c] at v; simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_one, Nat.add_zero] at v; omega

/-- `try_sub_mag_into`: none where the second one is longer, or something is borrowed at the end. -/
def trySubMag (β : Nat) (a b : List Nat) : Option (List Nat) :=
  if a.length < b.length ∨ (difference β a b).2 then none else some (subMag β a b)

/-- **`sub_mag` is the difference** of a number and one that's not above it, without zeros above. (`b` may not be longer, as no such number without
zeros above is.) -/
theorem subMag_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (h : b.length ≤ a.length) (le : value β b ≤ value β a) (ha : Limbs β a) (hb : Limbs β b) :
    value β (subMag β a b) = value β a - value β b ∧ Limbs β (subMag β a b) ∧ Normal (subMag β a b) := by
  obtain ⟨v, n, s⟩ := difference_right hβ h ha hb
  have : (difference β a b).2 = false := by
    have := difference_borrow hβ h ha hb
    cases hc : (difference β a b).2
    · rfl
    · exact absurd (this.1 hc) (by omega)
  simp only [this, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
  exact ⟨by rw [subMag, value_norm]; omega, s.norm, norm_normal _⟩

/-- `negate`'s loop: each limb's complement and what comes from below, and what goes above. -/
def negateFrom (β : Nat) : Bool → List Nat → List Nat × Bool
  | c, [] => ([], c)
  | c, x :: xs =>
    let s := carryingAdd β (β - 1 - x) c.toNat false
    let rest := negateFrom β s.2 xs
    (s.1 :: rest.1, rest.2)

/-- `negate`. -/
def negate (β : Nat) (xs : List Nat) : List Nat := (negateFrom β true xs).1

theorem negateFrom_right {β : Nat} (hβ : 1 < β) {xs : List Nat} (c : Bool) (hx : Limbs β xs) :
    value β (negateFrom β c xs).1 + value β xs + 1 + β ^ xs.length * (negateFrom β c xs).2.toNat = β ^ xs.length + c.toNat
      ∧ (negateFrom β c xs).1.length = xs.length ∧ Limbs β (negateFrom β c xs).1 := by
  induction xs generalizing c with
  | nil => cases c <;> simp [negateFrom, value, Limbs.nil]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := Limbs.cons.1 hx
    have hc := c.toNat_le
    obtain ⟨e, l⟩ := add_step (β := β) (x := β - 1 - x) (y := c.toNat) false (by omega) (by omega)
    obtain ⟨v, n, s⟩ := ih (carryingAdd β (β - 1 - x) c.toNat false).2 hxs
    refine ⟨?_, by simp [negateFrom, n], Limbs.cons.2 ⟨l, s⟩⟩
    have e : (carryingAdd β (β - 1 - x) c.toNat false).1 + β * (carryingAdd β (β - 1 - x) c.toNat false).2.toNat + x + 1 = β + c.toNat := by
      rw [e, Bool.toNat_false]; omega
    simp only [negateFrom, value, List.length_cons, Nat.pow_succ]
    generalize carryingAdd β (β - 1 - x) c.toNat false = one at *
    generalize negateFrom β one.2 xs = rest at *
    generalize β ^ xs.length = N at *
    generalize value β rest.1 = R at *
    generalize value β xs = V at *
    grind

/-- **`negate` is `-r` modulo `β^n`.** -/
theorem negate_right {β : Nat} (hβ : 1 < β) {xs : List Nat} (hx : Limbs β xs) :
    value β (negate β xs) = (β ^ xs.length - value β xs) % β ^ xs.length ∧ (negate β xs).length = xs.length ∧ Limbs β (negate β xs) := by
  obtain ⟨v, n, s⟩ := negateFrom_right hβ true hx
  have lt := value_lt hx
  have lt' := value_lt s
  rw [n] at lt'
  refine ⟨?_, n, s⟩
  simp only [negate, Bool.toNat_true] at v ⊢
  cases h : (negateFrom β true xs).2 <;> simp only [h, Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at v
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : value β xs = 0 := by omega
    rw [this, Nat.sub_zero, Nat.mod_self]; omega

end BigNumbers

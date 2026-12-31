import BigNumbers.Sums
import BigNumbers.Shifts

/-!
# The runtime's numbers

Natural numbers and integers as the runtime computes with them, on the limbs that their objects have: a small number comes as one limb, or as none
for 0 (`mag`, `signed_mag`). An integer is a sign and a magnitude. Two integers that fit 128 bits are computed there (`proofs/wide-ints`); this is
about all others, and holds for those, too.

A result of more than 32 limbs stays in its object as it was written, so none may have a zero above, by which two objects would be one number and not
equal: `addMag_normal` and `shlMag_normal` say so of sums and shifts to the left, `Normal` in the other theorems, and a product ends in `norm`.

| here | in the code | as read |
|---|---|---|
| `Held` | `engines/slean-rt/src/nat.rs` `number` | `3977d340` |
| `Held` | `engines/slean-rt/src/nat.rs` `in_word` | `b43c45c9` |
| `Held` | `engines/slean-rt/src/nat.rs` `mag` | `a77b568b` |
| `addMag` | `engines/slean-rt/src/nat.rs` `big_add` | `ec15f95d` |
| `addMag`: with 1 | `engines/slean-rt/src/nat.rs` `big_succ` | `b91364f7` |
| a small first number, or a longer second one (`natSub_below`): 0; two words or 128 bits: `WideInts.right_nat`, and with no difference there `WideInts.nothing_left`; else `long_sub` | `engines/slean-rt/src/nat.rs` `big_sub` | `f2f26a77` |
| `natSub_below`; else `natSub` | `engines/slean-rt/src/nat.rs` `long_sub` | `4df08718` |
| `mulMag` (`Products`) | `engines/slean-rt/src/nat.rs` `big_mul` | `aadd3ab3` |
| `andMag` | `engines/slean-rt/src/nat.rs` `big_land` | `06880fbf` |
| `orMag` | `engines/slean-rt/src/nat.rs` `big_lor` | `0285e5fa` |
| `xorMag` | `engines/slean-rt/src/nat.rs` `big_xor` | `6ee606f1` |
| `shlMag` | `engines/slean-rt/src/nat.rs` `shiftl` | `8df2bf9f` |
| by a number that's no word: 0; else `shrMag` | `engines/slean-rt/src/nat.rs` `big_shiftr` | `7e69a105` |
| `Held`, with a sign | `engines/slean-rt/src/nat.rs` `integer` | `c44ab4f9` |
| `Held`, with a sign | `engines/slean-rt/src/nat.rs` `signed_mag` | `22da33da` |
| what `write` says are the limbs | `engines/slean-base/src/number.rs` `Natural::written` | `5d862bc9` |
| two words: `WideInts.words_sum`; else `addMag` | `engines/slean-base/src/number.rs` `Natural::sum` | `b901e7f1` |
| `Natural::sum` | `engines/slean-base/src/number.rs` `Natural::plus` | `f7caf103` |
| 128 bits: `WideInts.wide_right`; else `subMag_right` | `engines/slean-base/src/number.rs` `Natural::difference` | `4808d3a5` |
| `cmpMag`; else `Natural::difference` | `engines/slean-base/src/number.rs` `Natural::minus` | `8ec8fab6` |
| `andMag` | `engines/slean-base/src/number.rs` `Natural::and` | `f98fa0ee` |
| `orMag` | `engines/slean-base/src/number.rs` `Natural::or` | `75b12fc1` |
| `xorMag` | `engines/slean-base/src/number.rs` `Natural::xor` | `7046da4d` |
| `intSum` | `engines/slean-base/src/number.rs` `Integer::sum` | `cd7abc88` |
| `intMul_right` | `engines/slean-base/src/number.rs` `Integer::times` | `7fb36fe8` |
| `tdiv_right` | `engines/slean-base/src/number.rs` `Integer::tdiv_tmod` | `7fea1742` |
| `ediv_right`, `by_zero`: one more, or one less, by the divisor's sign | `engines/slean-base/src/number.rs` `Integer::ediv_emod` | `cf2b844d` |
| `intCmp` | `engines/slean-base/src/number.rs` `Integer::cmp` | `9180112b` |
| `intNeg_right` | `engines/slean-rt/src/nat.rs` `int_big_neg` | `ca303b36` |
| `intSum` | `engines/slean-rt/src/nat.rs` `int_sum` | `8c3a70be` |
| `intSum` | `engines/slean-rt/src/nat.rs` `int_big_add` | `a21609de` |
| `intSum` | `engines/slean-rt/src/nat.rs` `int_big_sub` | `a80b5694` |
| `tdiv_right`, `ediv_right`, `quotient_below`, `cmpMag` | `engines/slean-rt/src/nat.rs` `int_quotient` | `08796796` |
| `tdiv_right`, `by_zero` | `engines/slean-rt/src/nat.rs` `int_big_div` | `bfba188d` |
| `tdiv_right`, `by_zero` | `engines/slean-rt/src/nat.rs` `int_big_mod` | `51199d76` |
| `ediv_right`, `by_zero` | `engines/slean-rt/src/nat.rs` `int_big_ediv` | `9d25dafb` |
| `ediv_right`, `by_zero` | `engines/slean-rt/src/nat.rs` `int_big_emod` | `7704b286` |
| `intMul_right` | `engines/slean-rt/src/nat.rs` `int_big_mul` | `ab63b319` |
| `intCmpByLength_right`: not above | `engines/slean-rt/src/nat.rs` `int_big_le` | `7bc55195` |
| `intCmpByLength_right`: below | `engines/slean-rt/src/nat.rs` `int_big_lt` | `448537a8` |
| `bigEq` | `engines/slean-rt/src/nat.rs` `big_eq` | `6b56d782` |
| `bigEq` | `engines/slean-rt/src/nat.rs` `int_big_eq` | `d9ba0cf5` |
| `same` | `engines/slean-rt/src/nat.rs` `same` | `519453b4` |
| `intCmpByLength` | `engines/slean-rt/src/nat.rs` `int_cmp` | `add82ed3` |
-/

namespace BigNumbers

/-- The integer with a sign and a magnitude. `Int::from_parts` leaves the sign of 0 out, and so does this. -/
def toInt (β : Nat) (n : Bool × List Nat) : Int := if n.1 then -(value β n.2 : Int) else value β n.2

/-- What a big number's object holds, and what `signed_mag` gives of a small one. -/
def Held (β : Nat) (xs : List Nat) : Prop := Limbs β xs ∧ Normal xs

/-- `int_sum`: `a + b`, or `a - b` where `minus` says so. -/
def intSum (β : Nat) (a b : Bool × List Nat) (minus : Bool) : Bool × List Nat :=
  let t := b.1 != minus
  if a.1 = t then (a.1, addMag β a.2 b.2) else
  match cmpMag a.2 b.2 with
  | .lt => (t, subMag β b.2 a.2)
  | _ => (a.1, subMag β a.2 b.2)

/-- A number that isn't below another one, both without zeros above, has as many limbs or more. -/
theorem length_le {β : Nat} (hβ : 0 < β) {a b : List Nat} (ha : Held β a) (hb : Held β b) (h : value β b ≤ value β a) : b.length ≤ a.length := by
  apply Nat.le_of_not_lt
  intro l
  have h1 := value_lt ha.1
  have h2 := hb.2.le_value (β := β) (by intro e; simp [e] at l)
  have h3 : β ^ a.length ≤ β ^ (b.length - 1) := Nat.pow_le_pow_right hβ (by omega)
  omega

/-- The limbs that a number's object holds. -/
def limbsOf (β : Nat) (n : Nat) : List Nat := if _h : n = 0 ∨ β ≤ 1 then [] else n % β :: limbsOf β (n / β)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem limbsOf_right {β : Nat} (hβ : 1 < β) (n : Nat) : value β (limbsOf β n) = n ∧ Held β (limbsOf β n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [limbsOf]
    split
    · have : n = 0 := by omega
      subst this
      exact ⟨rfl, .nil, by simp [Normal]⟩
    · obtain ⟨v, s, t⟩ := ih (n / β) (Nat.div_lt_self (by omega) hβ)
      refine ⟨by rw [value, v]; exact Nat.mod_add_div n β, Limbs.cons.2 ⟨Nat.mod_lt _ (by omega), s⟩, ?_⟩
      cases e : limbsOf β (n / β) with
      | nil =>
        rw [e] at v
        simp only [value] at v
        have : n < β := by
          rcases Nat.lt_or_ge n β with h | h
          · exact h
          · have := Nat.div_pos h (by omega); omega
        simp [Normal, Nat.mod_eq_of_lt this]; omega
      | cons x xs =>
        rw [e] at t
        simpa [Normal, List.getLast?_cons_cons] using t

/-- `big_sub`: 0 where the second number is the larger one. -/
def natSub (β : Nat) (a b : List Nat) : List Nat := (trySubMag β a b).getD []

/-- **`big_sub` is Lean's difference** of natural numbers. -/
theorem natSub_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Held β a) (hb : Held β b) :
    value β (natSub β a b) = value β a - value β b ∧ Held β (natSub β a b) := by
  have h0 : 0 < β := by omega
  rw [natSub, trySubMag]
  split
  · rename_i h
    -- the second one is the larger one then
    have less : value β a < value β b := by
      rcases h with h | h
      · apply Nat.lt_of_not_le
        intro le
        have := length_le h0 ha hb le
        omega
      · by_cases l : a.length < b.length
        · apply Nat.lt_of_not_le
          intro le
          have := length_le h0 ha hb le
          omega
        · exact (difference_borrow hβ (by omega) ha.1 hb.1).1 h
    exact ⟨by simp only [Option.getD_none, value]; omega, .nil, by simp [Normal]⟩
  · rename_i h
    have h := not_or.1 h
    have le : value β b ≤ value β a := by
      apply Nat.le_of_not_lt
      intro l
      exact h.2 ((difference_borrow hβ (by omega) ha.1 hb.1).2 l)
    exact subMag_right hβ (by omega) le ha.1 hb.1

/-- **What `big_sub` asks first:** where the second number is the longer one, or as long with a larger highest limb, it's the larger one, and nothing is left. -/
theorem natSub_below {β : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Held β a) (hb : Held β b)
    (h : a.length < b.length ∨ a.length = b.length ∧ a.getLastD 0 < b.getLastD 0) : value β a < value β b ∧ natSub β a b = [] := by
  have h0 : 0 < β := by omega
  have less : value β a < value β b := by
    rcases h with h | ⟨e, h⟩
    · apply Nat.lt_of_not_le
      intro le
      have := length_le h0 ha hb le
      omega
    · rcases List.eq_nil_or_concat a with rfl | ⟨as, x, rfl⟩
      · have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using e.symm)
        subst this
        simp at h
      · rcases List.eq_nil_or_concat b with rfl | ⟨bs, y, rfl⟩
        · simp at e
        · simp only [List.concat_eq_append, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_right_cancel_iff,
            List.getLastD_concat] at *
          have low := value_lt (β := β) (xs := as) (fun z hz => ha.1 z (by simp [hz]))
          have up : β ^ as.length * (x + 1) ≤ β ^ as.length * y := Nat.mul_le_mul_left _ h
          simp only [value_append, value, Nat.mul_zero, Nat.add_zero, ← e]
          rw [Nat.mul_succ] at up
          omega
  obtain ⟨v, n⟩ := natSub_right hβ ha hb
  refine ⟨less, ?_⟩
  apply Decidable.byContradiction
  intro ne
  have := n.2.le_value (β := β) ne
  have := Nat.pow_pos (n := (natSub β a b).length - 1) h0
  omega

/-- **`int_sum` is the sum, and the difference.** -/
theorem intSum_right {β : Nat} (hβ : 1 < β) {a b : Bool × List Nat} (ha : Held β a.2) (hb : Held β b.2) (minus : Bool) :
    toInt β (intSum β a b minus) = if minus then toInt β a - toInt β b else toInt β a + toInt β b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  have h0 : 0 < β := by omega
  simp only [intSum] at *
  have sum := (addMag_right hβ ha.1 hb.1).1
  have order := cmpMag_right h0 ha.1 hb.1 ha.2 hb.2
  have less (h : value β y ≤ value β x) := (subMag_right hβ (length_le h0 ha hb h) h ha.1 hb.1).1
  have more (h : value β x ≤ value β y) := (subMag_right hβ (length_le h0 hb ha h) h hb.1 ha.1).1
  generalize addMag β x y = p at *
  generalize subMag β x y = q at *
  generalize subMag β y x = r at *
  rw [order]
  rcases Nat.lt_trichotomy (value β x) (value β y) with l | e | g
  · rw [Nat.compare_eq_lt.2 l]
    have more := more (by omega)
    cases s <;> cases t <;> cases minus <;> simp [toInt, sum, more] <;> omega
  · rw [Nat.compare_eq_eq.2 e]
    have less := less (by omega)
    cases s <;> cases t <;> cases minus <;> simp [toInt, sum, less] <;> omega
  · rw [Nat.compare_eq_gt.2 g]
    have less := less (by omega)
    cases s <;> cases t <;> cases minus <;> simp [toInt, sum, less] <;> omega

/-- **`int_big_neg`:** the other sign. -/
theorem intNeg_right (β : Nat) (s : Bool) (x : List Nat) : toInt β (!s, x) = -toInt β (s, x) := by
  cases s <;> simp [toInt]

/-- **The sign of `int_big_mul`,** for a magnitude that is the product of the magnitudes. -/
theorem intMul_right {β : Nat} {a b : Bool × List Nat} {p : List Nat} (h : value β p = value β a.2 * value β b.2) :
    toInt β (a.1 != b.1, p) = toInt β a * toInt β b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  cases s <;> cases t <;> simp [toInt, h, Int.neg_mul, Int.mul_neg]

/-- The integer with this sign and this magnitude. -/
def signed (s : Bool) (m : Nat) : Int := if s then -(m : Int) else m

/-- `int_big_div` and `int_big_mod`: the quotient of the magnitudes, below zero where one of two is, and their remainder with the sign of the first one. -/
theorem tdiv_right (s t : Bool) (m n : Nat) : signed (s != t) (m / n) = (signed s m).tdiv (signed t n) ∧ signed s (m % n) = (signed s m).tmod (signed t n) := by
  cases s <;> cases t <;> simp [signed, Int.neg_tdiv, Int.tdiv_neg, Int.neg_tmod, Int.tmod_neg] <;> exact (Int.tmod_eq_emod_of_nonneg (by omega)).symm

/-- `int_quotient` of a number below the divisor (`cmpMag`): no quotient, and the number for its remainder, so with `up` one where it isn't 0. -/
theorem quotient_below {m n : Nat} (h : m < n) : m / n = 0 ∧ m % n = m := ⟨Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h⟩

/-- (Their divisor isn't 0: by 0 the quotient is 0 and the remainder the number itself, in the code and in Lean.) -/
theorem by_zero (a : Int) : a.tdiv 0 = 0 ∧ a.tmod 0 = a ∧ a / 0 = 0 ∧ a % 0 = a := by simp

/-- `int_quotient` with `up`, as `int_big_ediv` calls it, and `int_big_emod`: a number below zero that's no multiple has one more in its quotient, and in its
remainder what's left to the divisor. -/
theorem ediv_right (s t : Bool) (m n : Nat) (hn : 0 < n) :
    signed (s != t) (if s && m % n != 0 then m / n + 1 else m / n) = signed s m / signed t n
      ∧ ((if s && m % n != 0 then n - m % n else m % n : Nat) : Int) = signed s m % signed t n := by
  have d := Nat.div_add_mod m n
  have l := Nat.mod_lt m hn
  -- for a divisor above zero
  have pos : (if s then -(1 : Int) else 1) * (if s && m % n != 0 then m / n + 1 else m / n : Nat) = signed s m / n
      ∧ ((if s && m % n != 0 then n - m % n else m % n : Nat) : Int) = signed s m % n := by
    generalize m / n = q at *
    generalize m % n = r at *
    have hd : (m : Int) = n * q + r := by rw [← d]; push_cast; rfl
    cases s
    · simp only [signed, Bool.false_and, Bool.false_eq_true, ite_false, Int.one_mul]
      have := (Int.ediv_emod_unique (a := (m : Int)) (b := n) (q := q) (r := r) (by omega)).2 ⟨by rw [hd]; grind, by omega, by omega⟩
      exact ⟨this.1.symm, this.2.symm⟩
    · by_cases z : r = 0
      · subst z
        simp only [signed, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
        have := (Int.ediv_emod_unique (a := -(m : Int)) (b := n) (q := -q) (r := 0) (by omega)).2 ⟨by rw [hd]; grind, by omega, by omega⟩
        exact ⟨by rw [this.1]; grind, by rw [this.2]; rfl⟩
      · simp only [signed, Bool.true_and, bne_iff_ne.2 z, ite_true]
        have := (Int.ediv_emod_unique (a := -(m : Int)) (b := n) (q := -(q + 1)) (r := n - r) (by omega)).2 ⟨by rw [hd]; grind, by omega, by omega⟩
        exact ⟨by rw [this.1]; push_cast; grind, by rw [this.2]; omega⟩
  cases t
  · refine ⟨?_, pos.2⟩
    rw [show signed false n = (n : Int) from rfl, ← pos.1]
    cases s <;> simp [signed]
  · rw [show signed true n = -(n : Int) from rfl, Int.ediv_neg, Int.emod_neg, ← pos.1, ← pos.2]
    refine ⟨?_, rfl⟩
    cases s <;> simp [signed]
/-- `Integer::cmp`. -/
def intCmp (a b : Bool × List Nat) : Ordering :=
  match a.1, b.1 with
  | false, false => cmpMag a.2 b.2
  | true, true => cmpMag b.2 a.2
  | true, false => .lt
  | false, true => .gt

/-- **`Integer::cmp` is the order,** where 0 has no sign (which `Int::from_parts` sees to). -/
theorem intCmp_right {β : Nat} (hβ : 0 < β) {a b : Bool × List Nat} (ha : Held β a.2) (hb : Held β b.2)
    (za : a.1 = true → value β a.2 ≠ 0) (zb : b.1 = true → value β b.2 ≠ 0) : intCmp a b = compare (toInt β a) (toInt β b) := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  have cast (m n : Nat) : compare (m : Int) (n : Int) = compare m n := by
    rcases Nat.lt_trichotomy m n with l | e | g
    · rw [Nat.compare_eq_lt.2 l, Int.compare_eq_lt.2 (by omega)]
    · subst e; simp
    · rw [Nat.compare_eq_gt.2 g, Int.compare_eq_gt.2 (by omega)]
  have flip (m n : Nat) : compare (-(m : Int)) (-(n : Int)) = compare n m := by
    rcases Nat.lt_trichotomy m n with l | e | g
    · rw [Nat.compare_eq_gt.2 l, Int.compare_eq_gt.2 (by omega)]
    · subst e; simp
    · rw [Nat.compare_eq_lt.2 g, Int.compare_eq_lt.2 (by omega)]
  simp only at *
  cases s <;> cases t <;> simp only [intCmp, toInt, Bool.false_eq_true, ite_true, ite_false]
  · rw [cmpMag_right hβ ha.1 hb.1 ha.2 hb.2, cast]
  · have := zb rfl
    exact (Int.compare_eq_gt.2 (by omega)).symm
  · have := za rfl
    exact (Int.compare_eq_lt.2 (by omega)).symm
  · rw [cmpMag_right hβ hb.1 ha.1 hb.2 ha.2, flip]

/-- The number of limbs, below zero for a number that is: `length` in `int_cmp`. -/
def signedLength (a : Bool × List Nat) : Int := if a.1 then -(a.2.length : Int) else a.2.length

/-- `int_cmp`: by the lengths with their signs, and by the limbs where these are the same. -/
def intCmpByLength (a b : Bool × List Nat) : Ordering :=
  match compare (signedLength a) (signedLength b) with
  | .eq => if a.1 then cmpMag b.2 a.2 else cmpMag a.2 b.2
  | order => order

/-- **`int_cmp` asks what `Integer::cmp` asks,** where a number below zero has a limb. -/
theorem intCmpByLength_eq (a b : Bool × List Nat) (za : a.1 = true → a.2 ≠ []) (zb : b.1 = true → b.2 ≠ []) : intCmpByLength a b = intCmp a b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  have hx : s = true → 0 < x.length := fun h => List.length_pos_iff.2 (za h)
  have hy : t = true → 0 < y.length := fun h => List.length_pos_iff.2 (zb h)
  unfold intCmpByLength intCmp signedLength
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ite_true, ite_false] at *
  · rcases Nat.lt_trichotomy x.length y.length with l | e | g
    · rw [Int.compare_eq_lt.2 (by omega)]
      simp [cmpMag, Nat.ne_of_lt l, Nat.compare_eq_lt.2 l]
    · rw [Int.compare_eq_eq.2 (by omega)]
    · rw [Int.compare_eq_gt.2 (by omega)]
      simp [cmpMag, Nat.ne_of_gt g, Nat.compare_eq_gt.2 g]
  · have := hy trivial
    rw [Int.compare_eq_gt.2 (by omega)]
  · have := hx trivial
    rw [Int.compare_eq_lt.2 (by omega)]
  · rcases Nat.lt_trichotomy x.length y.length with l | e | g
    · rw [Int.compare_eq_gt.2 (by omega)]
      simp [cmpMag, Nat.ne_of_gt l, Nat.compare_eq_gt.2 l]
    · rw [Int.compare_eq_eq.2 (by omega)]
    · rw [Int.compare_eq_lt.2 (by omega)]
      simp [cmpMag, Nat.ne_of_lt g, Nat.compare_eq_lt.2 g]

/-- **`int_cmp` is the order of the two integers,** of any lengths and signs, where 0 has no sign: so `<` and `≤` of `Int`s are Lean's. -/
theorem intCmpByLength_right {β : Nat} (hβ : 0 < β) {a b : Bool × List Nat} (ha : Held β a.2) (hb : Held β b.2)
    (za : a.1 = true → value β a.2 ≠ 0) (zb : b.1 = true → value β b.2 ≠ 0) : intCmpByLength a b = compare (toInt β a) (toInt β b) := by
  rw [intCmpByLength_eq a b (fun h e => za h (by rw [e]; rfl)) (fun h e => zb h (by rw [e]; rfl)), intCmp_right hβ ha hb za zb]

/-- `same`: the signs, the first limbs, and then all. -/
def same (a b : Bool × List Nat) : Bool := a.1 == b.1 && (a.2.head? == b.2.head? && a.2 == b.2)

theorem same_iff (a b : Bool × List Nat) : same a b = true ↔ a = b := by
  rw [same, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => Prod.ext h.1 h.2.2, fun e => ⟨by rw [e], by rw [e], by rw [e]⟩⟩

/-- As many limbs with one value are the same limbs. -/
theorem same_length_limbs {β : Nat} : ∀ {a b : List Nat}, a.length = b.length → Limbs β a → Limbs β b → value β a = value β b → a = b
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, l, ha, hb, e => by
    rw [Limbs.cons] at ha hb
    simp only [value] at e
    have mx : (x + β * value β xs) % β = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha.1]
    have my : (y + β * value β ys) % β = y := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]
    have dx : (x + β * value β xs) / β = value β xs := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha.1, Nat.zero_add]
    have dy : (y + β * value β ys) / β = value β ys := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb.1, Nat.zero_add]
    rw [← mx, ← my, e, same_length_limbs (by simpa using l) ha.2 hb.2 (by rw [← dx, ← dy, e])]

/-- What a number has as limbs is one list alone, where none has a zero above. -/
theorem limbs_of_value {β : Nat} (hβ : 0 < β) {a b : List Nat} (ha : Held β a) (hb : Held β b) (e : value β a = value β b) : a = b := by
  have h1 := length_le hβ ha hb (Nat.le_of_eq e.symm)
  have h2 := length_le hβ hb ha (Nat.le_of_eq e)
  exact same_length_limbs (by omega) ha.1 hb.1 e

/-- What has the sign and the limbs of a number is one pair alone, where 0 has no sign. -/
theorem parts_of_number {β : Nat} (hβ : 0 < β) {a b : Bool × List Nat} (ha : Held β a.2) (hb : Held β b.2)
    (za : a.1 = true → value β a.2 ≠ 0) (zb : b.1 = true → value β b.2 ≠ 0) (e : toInt β a = toInt β b) : a = b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  have both : s = t ∧ value β x = value β y := by
    cases s <;> cases t <;> simp only [toInt, Bool.false_eq_true, ite_true, ite_false] at e
    · exact ⟨rfl, by omega⟩
    · have := zb rfl; simp only at this; omega
    · have := za rfl; simp only at this; omega
    · exact ⟨rfl, by omega⟩
  exact Prod.ext both.1 (limbs_of_value hβ ha hb both.2)

/-- That a word has the number `n`: it is the number itself, boxed, which only a small one is (`small`), or an object with the sign and the limbs `a`,
which only another one has. -/
def Has (β : Nat) (small : Int → Prop) (n : Int) : Option (Bool × List Nat) → Prop
  | none => small n
  | some a => ¬small n ∧ toInt β a = n ∧ Held β a.2 ∧ (a.1 = true → value β a.2 ≠ 0)

/-- `big_eq` and `int_big_eq` of two words: whether they are the same (`one`), else what their objects hold, where both are objects. -/
def bigEq (one : Bool) (a b : Option (Bool × List Nat)) : Bool :=
  one || match a, b with
    | some a, some b => same a b
    | _, _ => false

/-- **`big_eq` and `int_big_eq` say whether the two numbers are equal,** of any lengths and signs, boxed or not. `one`: one word is one number, and two
boxed numbers are one word where they are equal. -/
theorem bigEq_right {β : Nat} (hβ : 0 < β) {small : Int → Prop} {m n : Int} {a b : Option (Bool × List Nat)} (ha : Has β small m a) (hb : Has β small n b)
    {one : Bool} (h1 : one = true → m = n) (boxed : a = none → b = none → m = n → one = true) : bigEq one a b = decide (m = n) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  match a, b with
  | none, none => simpa only [bigEq, Bool.or_false] using ⟨h1, boxed rfl rfl⟩
  | none, some b => simpa only [bigEq, Bool.or_false] using ⟨h1, fun e => absurd (e ▸ ha) hb.1⟩
  | some a, none => simpa only [bigEq, Bool.or_false] using ⟨h1, fun e => absurd (e ▸ hb) ha.1⟩
  | some a, some b =>
    rw [bigEq, Bool.or_eq_true, same_iff]
    refine ⟨fun h => h.elim h1 fun e => ?_, fun e => .inr ?_⟩
    · rw [← ha.2.1, ← hb.2.1, e]
    · exact parts_of_number hβ ha.2.2.1 hb.2.2.1 ha.2.2.2 hb.2.2.2 (by rw [ha.2.1, hb.2.1, e])

end BigNumbers

import BigNumbers.Shifts
import BigNumbers.Sums

/-!
# Products by hand

`by_hand` is the schoolbook's product, a row for each limb of the one number: the row's products with the limbs of the other one, whose low halves are
added to the high ones of those before them, and then the rows before are added. `school` takes so many limbs of the shorter number at a time (four, in
the code), first those that it has beside whole rows (`school_right`). A square of up to twelve limbs has the products of two different limbs once, doubled, and each limb's square. A longer one has the products of
two different limbs four limbs at a time: first those of every four with all limbs above them, by `by_hand`, then those of each four with each other, then
the last pass that doubles them and adds the squares (`square`, `squareFours_right`). `add_mul` adds a row of products to what's there and gives what goes
above (`addMul_right`, as in `PowersModulo.lean`); `sparse` multiplies by the limbs of a longer number that aren't 0 alone, by `add_mul`.

`mul_mag` chooses among these by the numbers' lengths and shape, and takes `multiply` for the longer ones (`Karatsuba.lean`). The transform's products are a
parameter here, `transform`: they're taken for the products.

| here | in the code | as read |
|---|---|---|
| `byHand` | `engines/slean-base/src/mag/mul.rs` `by_hand` | `e43874f3` |
| `byHand` | `engines/slean-base/src/mag/mul.rs` `few` | `68f4d594` |
| `school`, `schoolFrom` | `engines/slean-base/src/mag/mul.rs` `school` | `edd95fce` |
| `school` | `engines/slean-base/src/mag/mul.rs` `by_rows` | `b2525cb0` |
| `addRow` | `engines/slean-base/src/mag/mul.rs` `add_row` | `497e198d` |
| `squareHand` | `engines/slean-base/src/mag/mul.rs` `few_squared` | `8d533e49` |
| `squareHand` | `engines/slean-base/src/mag/mul.rs` `some_squared` | `1247d6aa` |
| `products`, `carries`, `limb`, `addMul` | `engines/slean-base/src/mag/mul.rs` `add_mul` | `e26cccd6` |
| `addAt` | `engines/slean-base/src/mag.rs` `add_at` | `261b0c11` |
| `sparseFrom`, `sparse` | `engines/slean-base/src/mag/mul.rs` `sparse` | `3a0b5085` |
| `isSparse` | `engines/slean-base/src/mag/mul.rs` `is_sparse` | `b95be39b` |
| `rects`, `triangles`, `restPairs`, `squareFours` | `engines/slean-base/src/mag/mul.rs` `square` | `685cf5b2` |
| `doubled` | `engines/slean-base/src/mag/mul.rs` `doubled` | `c9543fa3` |
| `timesRow`, `timesLimb` | `engines/slean-base/src/mag/mul.rs` `times_limb` | `889ab2ac` |
| `mulMag` | `engines/slean-base/src/mag/mul.rs` `write_short_product` | `bc50f46d` |
| `mulMag` | `engines/slean-base/src/mag/mul.rs` `write_by_length` | `6d517922` |
| `mulMag` | `engines/slean-base/src/mag/mul.rs` `product_into` | `ac9ad095` |
| `mulMag` | `engines/slean-base/src/mag.rs` `mul_mag_into` | `295ec03a` |
-/

namespace BigNumbers

/-- A row: the products of `y` with the limbs, each one's low half plus the high one of the one before (`below` for the first), with the carry; and what's
above it. -/
def mulRow (β y : Nat) : (below : Nat) → (c : Bool) → List Nat → List Nat × Nat
  | below, c, [] => ([], below + c.toNat)
  | below, c, x :: xs =>
    let s := carryingAdd β (x * y % β) below c
    let r := mulRow β y (x * y / β) s.2 xs
    (s.1 :: r.1, r.2)

theorem mulRow_right {β y : Nat} (hy : y < β) {xs : List Nat} (hx : Limbs β xs) {below : Nat} (hb : below < β) (c : Bool) :
    value β (mulRow β y below c xs).1 + β ^ xs.length * (mulRow β y below c xs).2 = value β xs * y + below + c.toNat
      ∧ (mulRow β y below c xs).1.length = xs.length ∧ Limbs β (mulRow β y below c xs).1 := by
  have hβ : 0 < β := by omega
  induction xs generalizing below c with
  | nil => exact ⟨by simp [mulRow, value], rfl, .nil⟩
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    have high : x * y / β < β := by
      rw [Nat.div_lt_iff_lt_mul hβ]
      exact Nat.mul_lt_mul'' lx hy
    obtain ⟨one, lt⟩ := add_step c (Nat.mod_lt (x * y) hβ) hb
    obtain ⟨v, n, l⟩ := ih lxs high (carryingAdd β (x * y % β) below c).2
    have d := Nat.div_add_mod (x * y) β
    simp only [mulRow]
    generalize mulRow β y (x * y / β) (carryingAdd β (x * y % β) below c).2 xs = r at *
    generalize carryingAdd β (x * y % β) below c = s at *
    refine ⟨?_, by simp [n], Limbs.cons.2 ⟨lt, l⟩⟩
    simp only [value, List.length_cons, Nat.pow_succ]
    have e : β ^ xs.length * β * r.2 = β * (β ^ xs.length * r.2) := by grind
    have e' : (x + β * value β xs) * y = x * y + β * (value β xs * y) := by grind
    have v' : β * value β r.1 + β * (β ^ xs.length * r.2) = β * (value β xs * y) + β * (x * y / β) + β * s.2.toNat := by
      rw [← Nat.mul_add, v, Nat.mul_add, Nat.mul_add]
    rw [e, e']
    omega

theorem mul_eq_less {a b : Nat} (ha : 0 < a) (hb : 0 < b) : a * b = (a - 1) * (b - 1) + (a - 1) + (b - 1) + 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  grind

/-- One row of `by_hand`: the products of `y` with `below` at the lowest one, and the rows before: the lowest limb is the answer's next one, and the others with
what's above are the sum for the next row. -/
def handRow (β : Nat) (xs : List Nat) (sum : List Nat) (y below : Nat) : Nat × List Nat :=
  let p := mulRow β y below false xs
  let s := row (carryingAdd β) false p.1 sum
  (s.1.headD 0, s.1.tail ++ [p.2 + s.2.toNat])

theorem handRow_right {β : Nat} {xs sum : List Nat} {y below : Nat} (hy : y < β) (hx : Limbs β xs) (hs : Limbs β sum) (n : sum.length = xs.length)
    (some : 0 < xs.length) (hb : below < β) :
    (handRow β xs sum y below).1 + β * value β (handRow β xs sum y below).2 = value β xs * y + below + value β sum
      ∧ (handRow β xs sum y below).1 < β ∧ (handRow β xs sum y below).2.length = xs.length ∧ Limbs β (handRow β xs sum y below).2 := by
  have hβ : 0 < β := by omega
  obtain ⟨v, k, l⟩ := mulRow_right hy hx hb false
  simp only [handRow]
  generalize mulRow β y below false xs = p at *
  obtain ⟨v', k', l'⟩ := row_add false (by omega) l hs
  generalize row (carryingAdd β) false p.1 sum = s at *
  match hs' : s.1, k' with
  | [], k' => simp at k'; omega
  | z :: zs, k' =>
    rw [hs'] at v' l'
    obtain ⟨lz, lzs⟩ := Limbs.cons.1 l'
    have k' : zs.length + 1 = xs.length := by simpa [k] using k'
    simp only [List.headD_cons, List.tail_cons]
    simp only [Bool.toNat_false, Nat.add_zero] at v v'
    have whole : z + β * value β (zs ++ [p.2 + s.2.toNat]) = value β xs * y + below + value β sum := by
      rw [value_append, value, value, Nat.mul_zero, Nat.add_zero]
      rw [value, k] at v'
      have e : β * (value β zs + β ^ zs.length * (p.2 + s.2.toNat)) = β * value β zs + β ^ xs.length * p.2 + β ^ xs.length * s.2.toNat := by
        rw [← k', Nat.pow_succ]; grind
      rw [e]
      omega
    refine ⟨whole, lz, by simp [k'], Limbs.append.2 ⟨lzs, Limbs.cons.2 ⟨?_, .nil⟩⟩⟩
    -- all of it is less than `β^(n+1)`, so what's above fits a limb
    have hV := value_lt hx
    have hS := value_lt hs
    rw [n] at hS
    have bound : value β xs * y + below + value β sum < β ^ xs.length * β := by
      have h1 : value β xs * y ≤ (β ^ xs.length - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [mul_eq_less (by omega : 0 < β ^ xs.length) hβ]
      omega
    rw [value] at v'
    apply Nat.lt_of_not_le
    intro big
    have h2 : β ^ xs.length * β ≤ β ^ xs.length * (p.2 + s.2.toNat) := Nat.mul_le_mul_left _ big
    rw [Nat.mul_add] at h2
    rw [k] at v'
    omega

/-- `by_hand`: a row for each limb of the one number (`ys`); `rs` is what's there already, or zeros. -/
def byHand (β : Nat) (xs : List Nat) : (sum : List Nat) → (ys rs : List Nat) → List Nat
  | sum, y :: ys, rs => (handRow β xs sum y (rs.headD 0)).1 :: byHand β xs (handRow β xs sum y (rs.headD 0)).2 ys rs.tail
  | sum, [], _ => sum

/-- **`by_hand` is the product,** and what's there already. -/
theorem byHand_right {β : Nat} {xs sum ys rs : List Nat} (hx : Limbs β xs) (some : 0 < xs.length) (hs : Limbs β sum) (n : sum.length = xs.length)
    (hy : Limbs β ys) (hr : Limbs β rs) (m : rs.length = ys.length) :
    value β (byHand β xs sum ys rs) = value β xs * value β ys + value β rs + value β sum
      ∧ (byHand β xs sum ys rs).length = xs.length + ys.length ∧ Limbs β (byHand β xs sum ys rs) := by
  induction ys generalizing sum rs with
  | nil =>
    have : rs = [] := List.length_eq_zero_iff.1 (by simpa using m)
    subst this
    exact ⟨by simp [byHand, value], by simpa [byHand] using n, hs⟩
  | cons y ys ih => match rs, m with
    | r :: rs, m =>
      obtain ⟨ly, lys⟩ := Limbs.cons.1 hy
      obtain ⟨lr, lrs⟩ := Limbs.cons.1 hr
      obtain ⟨v, lt, k, l⟩ := handRow_right (below := r) ly hx hs n some lr
      obtain ⟨v', k', l'⟩ := ih l k lys lrs (by simpa using m)
      simp only [byHand, List.headD_cons, List.tail_cons]
      generalize handRow β xs sum y r = s at *
      refine ⟨?_, by simp [k']; omega, Limbs.cons.2 ⟨lt, l'⟩⟩
      rw [value, v', value, value]
      have : β * (value β xs * value β ys + value β rs + value β s.2) = β * (value β xs * value β ys) + β * value β rs + β * value β s.2 := by grind
      have : value β xs * (y + β * value β ys) = value β xs * y + β * (value β xs * value β ys) := by grind
      omega

/-- `school`, from the lowest limb of a piece of `ys` on: `rs` is what's there of the pieces before, as long as `xs`. -/
def schoolFrom (β rows : Nat) (xs : List Nat) (rs ys : List Nat) : List Nat :=
  if _h : ys = [] ∨ rows = 0 then rs else
    let s := byHand β (ys.take rows) (List.replicate (ys.take rows).length 0) xs rs
    s.take (ys.take rows).length ++ schoolFrom β rows xs (s.drop (ys.take rows).length) (ys.drop rows)
termination_by ys.length
decreasing_by
  have : 0 < ys.length := List.length_pos_iff.2 (fun h => _h (.inl h))
  simp; omega

/-- **`school` is the product,** by so many limbs at a time. -/
theorem schoolFrom_right {β rows : Nat} (hr0 : 0 < rows) {xs rs ys : List Nat} (hβ : 0 < β) (hx : Limbs β xs) (hr : Limbs β rs) (hy : Limbs β ys)
    (n : rs.length = xs.length) :
    value β (schoolFrom β rows xs rs ys) = value β xs * value β ys + value β rs ∧ (schoolFrom β rows xs rs ys).length = xs.length + ys.length
      ∧ Limbs β (schoolFrom β rows xs rs ys) := by
  induction h : ys.length using Nat.strongRecOn generalizing rs ys with
  | ind k ih =>
    rw [schoolFrom]
    split
    · rename_i c
      have : ys = [] := c.resolve_right (by omega)
      subst this
      exact ⟨by simp [value], by rw [n, ← h]; rfl, hr⟩
    · rename_i c
      have some : 0 < ys.length := List.length_pos_iff.2 (fun h => c (.inl h))
      have here : 0 < (ys.take rows).length := by simp; omega
      obtain ⟨v, m, l⟩ := byHand_right (hy.take rows) here (Limbs.zeros hβ (ys.take rows).length) (by simp) hx hr n
      rw [value_zeros, Nat.add_zero] at v
      simp only
      generalize hs : byHand β (ys.take rows) (List.replicate (ys.take rows).length 0) xs rs = s at *
      have cut := value_take_drop (β := β) s (ys.take rows).length
      have cut' := value_take_drop (β := β) ys rows
      have len : (s.take (ys.take rows).length).length = (ys.take rows).length := by simp only [List.length_take] at m ⊢; omega
      have rest : (s.drop (ys.take rows).length).length = xs.length := by rw [List.length_drop, m]; omega
      obtain ⟨v', m', l'⟩ := ih (ys.drop rows).length (by simp; omega) (rs := s.drop (ys.take rows).length) (ys := ys.drop rows) (l.drop _) (hy.drop _) rest rfl
      refine ⟨?_, ?_, Limbs.append.2 ⟨l.take _, l'⟩⟩
      · rw [value_append, len, v']
        rw [len] at cut
        have : β ^ (ys.take rows).length * (value β xs * value β (ys.drop rows) + value β (s.drop (ys.take rows).length))
            = value β xs * (β ^ (ys.take rows).length * value β (ys.drop rows)) + β ^ (ys.take rows).length * value β (s.drop (ys.take rows).length) := by grind
        rw [this]
        have : value β xs * value β ys = value β xs * value β (ys.take rows) + value β xs * (β ^ (ys.take rows).length * value β (ys.drop rows)) := by
          rw [← Nat.mul_add, ← cut']
        rw [this, Nat.mul_comm (value β xs) (value β (ys.take rows))]
        omega
      · rw [List.length_append, len, m', List.length_drop, List.length_take]
        omega

/-- `school`: first what the shorter number has beside whole rows, one limb to `rows` of them, and then whole rows. -/
def school (β rows : Nat) (xs ys : List Nat) : List Nat :=
  if ys = [] then List.replicate xs.length 0 else
    let k := 1 + (ys.length - 1) % rows
    let s := byHand β (ys.take k) (List.replicate k 0) xs (List.replicate xs.length 0)
    s.take k ++ schoolFrom β rows xs (s.drop k) (ys.drop k)

/-- What's left for the whole rows is whole rows: `as_chunks` leaves no limb over. -/
theorem whole_rows (n rows : Nat) : rows ∣ n - (1 + (n - 1) % rows) :=
  ⟨(n - 1) / rows, by have := Nat.div_add_mod (n - 1) rows; omega⟩

/-- **`school` is the product.** -/
theorem school_right {β rows : Nat} (hr0 : 0 < rows) {xs ys : List Nat} (hβ : 0 < β) (hx : Limbs β xs) (hy : Limbs β ys) :
    value β (school β rows xs ys) = value β xs * value β ys ∧ (school β rows xs ys).length = xs.length + ys.length ∧ Limbs β (school β rows xs ys) := by
  rw [school]
  split
  · rename_i h; subst h
    exact ⟨by rw [value_zeros]; simp [value], by simp, .zeros hβ _⟩
  rename_i ne
  have some : 0 < ys.length := List.length_pos_iff.2 ne
  have kpos : 0 < 1 + (ys.length - 1) % rows := by omega
  have kle : 1 + (ys.length - 1) % rows ≤ ys.length := by
    have := Nat.mod_le (ys.length - 1) rows; omega
  generalize 1 + (ys.length - 1) % rows = k at kpos kle ⊢
  have tl : (ys.take k).length = k := by simp; omega
  obtain ⟨v, m, l⟩ := byHand_right (sum := List.replicate k 0) (rs := List.replicate xs.length 0) (hy.take k) (by omega) (Limbs.zeros hβ k) (by simp; omega) hx
    (Limbs.zeros hβ xs.length) (by simp)
  rw [value_zeros, value_zeros, Nat.add_zero] at v
  simp only
  generalize byHand β (ys.take k) (List.replicate k 0) xs (List.replicate xs.length 0) = s at *
  have cut := value_take_drop (β := β) s k
  have cut' := value_take_drop (β := β) ys k
  have len : (s.take k).length = k := by simp; omega
  have rest : (s.drop k).length = xs.length := by simp; omega
  obtain ⟨v', m', l'⟩ := schoolFrom_right hr0 hβ hx (l.drop k) (hy.drop k) rest
  refine ⟨?_, ?_, Limbs.append.2 ⟨l.take _, l'⟩⟩
  · rw [value_append, len, v']
    rw [len] at cut
    rw [tl] at cut'
    have e1 : β ^ k * (value β xs * value β (ys.drop k) + value β (s.drop k)) = value β xs * (β ^ k * value β (ys.drop k)) + β ^ k * value β (s.drop k) := by grind
    have e2 : value β xs * value β ys = value β (ys.take k) * value β xs + value β xs * (β ^ k * value β (ys.drop k)) := by
      rw [cut', Nat.mul_add, Nat.mul_comm (value β xs) (value β (ys.take k))]
    rw [e1, e2]; omega
  · rw [List.length_append, len, m', List.length_drop]; omega

/-! ## A row of products added: `add_mul` -/

/-- `carrying_mul` with each limb of `x`, the high half going into the next: the low halves, and the last high one. -/
def products (β a : Nat) : Nat → List Nat → List Nat × Nat
  | r, [] => ([], r)
  | r, x :: xs =>
    let rest := products β a ((a * x + r) / β) xs
    ((a * x + r) % β :: rest.1, rest.2)

/-- `overflowing_add` and then `carrying_add`: the sum's limbs, and the last carry. -/
def carries (β : Nat) : Nat → List Nat → List Nat → List Nat × Nat
  | c, x :: xs, y :: ys =>
    let rest := carries β ((x + y + c) / β) xs ys
    ((x + y + c) % β :: rest.1, rest.2)
  | c, _, _ => ([], c)

/-- `add_mul`'s work for one limb `r` and one limb `a`: the limb, and what's `above` after it. -/
def limb (β a : Nat) (x : List Nat) (r : Nat) (above : List Nat) : Nat × List Nat :=
  let low := products β a r x
  let sum := carries β 0 low.1 above
  (sum.1.headD 0, sum.1.tail ++ [low.2 + sum.2])

/-- `add_mul`: `r += a·x`, and what goes above it. -/
def addMul (β : Nat) (x : List Nat) : List Nat → List Nat → List Nat → List Nat × List Nat
  | above, r :: rs, a :: as =>
    let one := limb β a x r above
    let rest := addMul β x one.2 rs as
    (one.1 :: rest.1, rest.2)
  | above, rs, _ => (rs, above)

theorem products_right {β a r : Nat} (hβ : 0 < β) (x : List Nat) :
    value β (products β a r x).1 + β ^ x.length * (products β a r x).2 = r + a * value β x
      ∧ (products β a r x).1.length = x.length ∧ Limbs β (products β a r x).1 := by
  induction x generalizing r with
  | nil => simp [products, value, Limbs]
  | cons x xs ih =>
    obtain ⟨h, hl, hs⟩ := ih (r := (a * x + r) / β)
    refine ⟨?_, by simp [products, hl], ?_⟩
    · have := Nat.div_add_mod (a * x + r) β
      simp only [products, value, List.length_cons, Nat.pow_succ]
      grind
    · intro y hy
      simp only [products, List.mem_cons] at hy
      cases hy with
      | inl hy => exact hy ▸ Nat.mod_lt _ hβ
      | inr hy => exact hs y hy

theorem carries_right {β c : Nat} (hβ : 0 < β) (xs ys : List Nat) (h : xs.length = ys.length) :
    value β (carries β c xs ys).1 + β ^ xs.length * (carries β c xs ys).2 = value β xs + value β ys + c
      ∧ (carries β c xs ys).1.length = xs.length ∧ Limbs β (carries β c xs ys).1 := by
  induction xs generalizing c ys with
  | nil => cases ys <;> simp_all [carries, value, Limbs]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hv, hl, hs⟩ := ih (c := (x + y + c) / β) ys (by simpa using h)
      refine ⟨?_, by simp [carries, hl], ?_⟩
      · have := Nat.div_add_mod (x + y + c) β
        simp only [carries, value, List.length_cons, Nat.pow_succ]
        grind
      · intro z hz
        simp only [carries, List.mem_cons] at hz
        cases hz with
        | inl hz => exact hz ▸ Nat.mod_lt _ hβ
        | inr hz => exact hs z hz

/-- A limb and what's above it are `r + a·x` and what was above; the last sum, which nothing carries on, fits a limb. -/
theorem limb_right {β a r : Nat} {x above : List Nat} (hβ : 0 < β) (hx : x ≠ []) (hl : above.length = x.length)
    (ha : a < β) (hr : r < β) (xs : Limbs β x) (as : Limbs β above) :
    (limb β a x r above).1 + β * value β (limb β a x r above).2 = r + a * value β x + value β above
      ∧ (limb β a x r above).1 < β ∧ (limb β a x r above).2.length = x.length ∧ Limbs β (limb β a x r above).2 := by
  obtain ⟨pv, pl, ps⟩ := products_right (a := a) (r := r) hβ x
  obtain ⟨cv, cl, cs⟩ := carries_right (c := 0) hβ (products β a r x).1 above (by omega)
  simp only [limb]
  generalize products β a r x = p at *
  generalize hsum : carries β 0 p.1 above = sum at *
  obtain ⟨s, carry⟩ := sum
  cases s with
  | nil => simp only [List.length_nil] at cl; exact absurd (List.length_eq_zero_iff.1 (by omega)) hx
  | cons d ds =>
    simp only [List.headD_cons, List.tail_cons, value_append, List.length_append, List.length_cons, List.length_nil, value] at *
    have hlen : ds.length + 1 = x.length := by omega
    have hd : d < β := cs d (by simp)
    -- all of it is below `β^(W+1)`
    have hxv := value_lt xs
    have hav := value_lt as
    have eq : d + β * (value β ds + β ^ ds.length * (p.2 + carry + β * 0)) = r + a * value β x + value β above := by
      rw [← hlen, Nat.pow_succ] at pv
      rw [pl, ← hlen, Nat.pow_succ] at cv
      grind
    have small : p.2 + carry < β := by
      apply Decidable.byContradiction
      intro big
      have big : β ≤ p.2 + carry := by omega
      have h1 : β ^ ds.length * β ≤ β ^ ds.length * (p.2 + carry) := Nat.mul_le_mul_left _ big
      have h2 : β * (β ^ ds.length * β) ≤ β * (β ^ ds.length * (p.2 + carry)) := Nat.mul_le_mul_left _ h1
      rw [hl, ← hlen, Nat.pow_succ] at hav
      rw [← hlen, Nat.pow_succ] at hxv
      have h3 : a * value β x ≤ (β - 1) * (β ^ ds.length * β - 1) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 1 ≤ β ^ ds.length * β := by omega
      obtain ⟨p1, hp1⟩ : ∃ p1, β ^ ds.length * β = p1 + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h4).symm⟩
      obtain ⟨b1, hb1⟩ : ∃ b1, β = b1 + 1 := ⟨β - 1, by omega⟩
      have e1 : (β - 1) * (β ^ ds.length * β - 1) = b1 * p1 := by rw [hp1]; congr 1; omega
      have e2 : β * (β ^ ds.length * β) = b1 * p1 + b1 + p1 + 1 := by rw [hp1, hb1]; grind
      have e3 : r + a * value β x + value β above = d + β * value β ds + β * (β ^ ds.length * (p.2 + carry)) := by
        rw [← eq]; grind
      omega
    refine ⟨by simpa using eq, hd, by omega, ?_⟩
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    cases hy with
    | inl hy => exact cs y (by simp [hy])
    | inr hy => exact hy ▸ small

/-- **`add_mul` gives `r + a·x`**, and what was above, in as many limbs of `r` and of what's above as there were; no sum in it passes a limb. -/
theorem addMul_right {β : Nat} {x : List Nat} (hβ : 0 < β) (hx : x ≠ []) (xs : Limbs β x) {above rs as : List Nat}
    (hl : above.length = x.length) (hn : rs.length = as.length) (abs : Limbs β above) (rss : Limbs β rs) (ass : Limbs β as) :
    value β (addMul β x above rs as).1 + β ^ rs.length * value β (addMul β x above rs as).2
        = value β rs + value β as * value β x + value β above
      ∧ (addMul β x above rs as).1.length = rs.length ∧ (addMul β x above rs as).2.length = x.length
      ∧ Limbs β (addMul β x above rs as).1 ∧ Limbs β (addMul β x above rs as).2 := by
  induction rs generalizing as above with
  | nil => cases as <;> simp_all [addMul, value, Limbs]
  | cons r rs ih =>
    cases as with
    | nil => simp at hn
    | cons a as =>
      obtain ⟨v1, l1, n1, s1⟩ := limb_right (r := r) hβ hx hl (ass a (by simp)) (rss r (by simp)) xs abs
      obtain ⟨v, l, n, s, t⟩ := ih (above := (limb β a x r above).2) (as := as) n1 (by simpa using hn) s1
        (fun y hy => rss y (by simp [hy])) (fun y hy => ass y (by simp [hy]))
      refine ⟨?_, by simp [addMul, l], by simpa [addMul] using n, ?_, by simpa [addMul] using t⟩
      · simp only [addMul, value, List.length_cons, Nat.pow_succ]
        generalize limb β a x r above = one at *
        generalize addMul β x one.2 rs as = more at *
        grind
      · intro y hy
        simp only [addMul, List.mem_cons] at hy
        cases hy with
        | inl hy => exact hy ▸ l1
        | inr hy => exact s y hy

/-! ## Squares -/

/-- `add_row`: a row with nothing below it, and what the rows before have there. -/
def addRow (β x : Nat) (ys sum : List Nat) : List Nat := (handRow β ys sum x 0).1 :: (handRow β ys sum x 0).2

theorem addRow_right {β x : Nat} {ys sum : List Nat} (hx : x < β) (hy : Limbs β ys) (hs : Limbs β sum) (n : sum.length = ys.length) (some : 0 < ys.length) :
    value β (addRow β x ys sum) = value β ys * x + value β sum ∧ (addRow β x ys sum).length = ys.length + 1 ∧ Limbs β (addRow β x ys sum) := by
  obtain ⟨v, lt, k, l⟩ := handRow_right (below := 0) hx hy hs n some (by omega)
  exact ⟨by rw [addRow, value, v]; omega, by simp [addRow, k], Limbs.cons.2 ⟨lt, l⟩⟩

/-- The products of two different limbs once, by the powers of `β` that they have, less one. -/
def crossValue (β : Nat) : List Nat → Nat
  | [] => 0
  | x :: ys => value β ys * x + β ^ 2 * crossValue β ys

/-- `square_by_hand`'s rows: `c` is what the rows before have at this one, as many limbs as it has products; its two lowest limbs are done then. -/
def crossFrom (β : Nat) : (a c : List Nat) → List Nat
  | x :: y :: ys, c => (addRow β x (y :: ys) c).take 2 ++ crossFrom β (y :: ys) ((addRow β x (y :: ys) c).drop 2)
  | _, c => c

theorem crossFrom_right {β : Nat} (a : List Nat) {c : List Nat} (ha : Limbs β a) (hc : Limbs β c) (n : c.length = a.length - 1) :
    value β (crossFrom β a c) = value β c + crossValue β a ∧ (crossFrom β a c).length = 2 * (a.length - 1) ∧ Limbs β (crossFrom β a c) := by
  induction a generalizing c with
  | nil =>
    have : c = [] := List.length_eq_zero_iff.1 (by simpa using n)
    subst this
    exact ⟨rfl, rfl, .nil⟩
  | cons x ys ih => cases ys with
    | nil =>
      have : c = [] := List.length_eq_zero_iff.1 (by simpa using n)
      subst this
      exact ⟨by simp [crossFrom, value, crossValue], rfl, .nil⟩
    | cons y ys =>
      obtain ⟨lx, ls⟩ := Limbs.cons.1 ha
      obtain ⟨v, k, l⟩ := addRow_right lx ls hc (by simpa using n) (by simp)
      simp only [crossFrom]
      generalize addRow β x (y :: ys) c = s at *
      have k : s.length = ys.length + 2 := by simpa using k
      obtain ⟨v', k', l'⟩ := ih ls (l.drop 2) (by simp [k])
      have cut := value_take_drop (β := β) s 2
      have two : (s.take 2).length = 2 := by simp [k]
      rw [two] at cut
      refine ⟨?_, by rw [List.length_append, two, k']; simp; omega, Limbs.append.2 ⟨l.take 2, l'⟩⟩
      have e : crossValue β (x :: y :: ys) = value β (y :: ys) * x + β ^ 2 * crossValue β (y :: ys) := rfl
      rw [value_append, two, v', e, Nat.mul_add]
      omega

/-- The squares of the limbs, as two limbs each. -/
def squares (β : Nat) (a : List Nat) : List Nat := a.flatMap fun x => [x * x % β, x * x / β]

theorem squares_right {β : Nat} {a : List Nat} (ha : Limbs β a) :
    value β (squares β a) + 2 * β * crossValue β a = value β a * value β a ∧ (squares β a).length = 2 * a.length ∧ Limbs β (squares β a) := by
  induction a with
  | nil => exact ⟨rfl, rfl, .nil⟩
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 ha
    obtain ⟨v, n, l⟩ := ih lxs
    have hβ : 0 < β := by omega
    have e : squares β (x :: xs) = x * x % β :: x * x / β :: squares β xs := rfl
    have high : x * x / β < β := by
      rw [Nat.div_lt_iff_lt_mul hβ]
      exact Nat.mul_lt_mul'' lx lx
    rw [e]
    refine ⟨?_, by simp [n]; omega, Limbs.cons.2 ⟨Nat.mod_lt _ hβ, Limbs.cons.2 ⟨high, l⟩⟩⟩
    have d := Nat.mod_add_div (x * x) β
    simp only [value, crossValue]
    have h1 : x * x % β + β * (x * x / β + β * value β (squares β xs)) = x * x + β * β * value β (squares β xs) := by
      rw [Nat.mul_add, ← Nat.add_assoc, d]; grind
    have h2 : (x + β * value β xs) * (x + β * value β xs) = x * x + 2 * β * (value β xs * x) + β * β * (value β xs * value β xs) := by grind
    rw [h1, h2, ← v]
    grind

/-- `square_by_hand`: the products of two different limbs, a limb up and doubled, and the squares, with one carry over both limbs of each. -/
def squareHand (w : Nat) (a : List Nat) : List Nat :=
  let cross := crossFrom (2 ^ w) a (List.replicate (a.length - 1) 0) ++ [0]
  (row (carryingAdd (2 ^ w)) false (shlFrom w 1 0 (0 :: cross)).1 (squares (2 ^ w) a)).1

/-- **`square_by_hand` is the square.** -/
theorem squareHand_right {w : Nat} (hw : 0 < w) {a : List Nat} (ha : Limbs (2 ^ w) a) (some : 0 < a.length) :
    value (2 ^ w) (squareHand w a) = value (2 ^ w) a * value (2 ^ w) a ∧ (squareHand w a).length = 2 * a.length ∧ Limbs (2 ^ w) (squareHand w a) := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  obtain ⟨v, n, l⟩ := crossFrom_right a ha (Limbs.zeros hβ (a.length - 1)) (by simp)
  rw [value_zeros, Nat.zero_add] at v
  obtain ⟨sq, m, ls⟩ := squares_right ha
  simp only [squareHand]
  have lc : Limbs (2 ^ w) (0 :: (crossFrom (2 ^ w) a (List.replicate (a.length - 1) 0) ++ [0])) :=
    Limbs.cons.2 ⟨hβ, Limbs.append.2 ⟨l, Limbs.cons.2 ⟨hβ, .nil⟩⟩⟩
  obtain ⟨t, k, lt, _⟩ := shlFrom_right (k := 1) hw lc hβ
  have vc : value (2 ^ w) (0 :: (crossFrom (2 ^ w) a (List.replicate (a.length - 1) 0) ++ [0])) = 2 ^ w * crossValue (2 ^ w) a := by
    simp [value, value_append, v]
  have nc : (0 :: (crossFrom (2 ^ w) a (List.replicate (a.length - 1) 0) ++ [0])).length = 2 * a.length := by simp [n]; omega
  rw [vc, nc] at t
  rw [nc] at k
  generalize shlFrom w 1 0 (0 :: (crossFrom (2 ^ w) a (List.replicate (a.length - 1) 0) ++ [0])) = s at *
  obtain ⟨u, k', l'⟩ := row_add false (by omega) lt ls
  generalize row (carryingAdd (2 ^ w)) false s.1 (squares (2 ^ w) a) = r at *
  refine ⟨?_, by omega, l'⟩
  -- the square has room, so nothing goes above
  have room : value (2 ^ w) a * value (2 ^ w) a < (2 ^ w) ^ (2 * a.length) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul'' (value_lt ha) (value_lt ha)
  generalize 2 ^ w = β at *
  simp only [Nat.pow_one, Nat.zero_div, Nat.add_zero] at t
  simp only [k, Bool.toNat_false, Nat.add_zero] at u
  have whole : value β r.1 + β ^ (2 * a.length) * (r.2.toNat + s.2) = value β a * value β a := by
    rw [← sq, Nat.mul_add]
    have : 2 * β * crossValue β a = β * crossValue β a * 2 := by grind
    omega
  have none : r.2.toNat + s.2 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have : β ^ (2 * a.length) * 1 ≤ β ^ (2 * a.length) * (r.2.toNat + s.2) := Nat.mul_le_mul_left _ pos
    omega
  rw [none] at whole
  simpa using whole

/-- `add_at`: `x` added from the limb `j` of `r` on; its limbs past the end of `r` are left out, and so is what goes above `r`. -/
def addAt (β : Nat) (r : List Nat) (j : Nat) (x : List Nat) : List Nat := r.take j ++ (sum β (r.drop j) (x.take (r.length - j))).1

/-- What `add_at` gives: `r + x·β^j` modulo `β^n` for the `n` limbs of `r`. -/
theorem addAt_right {β : Nat} (hβ : 1 < β) {r x : List Nat} {j : Nat} (hr : Limbs β r) (hx : Limbs β x) (ha : j ≤ r.length)
    (fits : j + x.length ≤ r.length) :
    ∃ c, value β (addAt β r j x) + β ^ r.length * c = value β r + β ^ j * value β x ∧ (addAt β r j x).length = r.length
      ∧ Limbs β (addAt β r j x) := by
  have xt : x.take (r.length - j) = x := List.take_of_length_le (by omega)
  simp only [addAt, xt]
  have dl : (r.drop j).length = r.length - j := by simp
  obtain ⟨v, l, L⟩ := sum_right hβ (by omega) (hr.drop j) hx
  rw [dl] at v l
  have tl : (r.take j).length = j := by simp; omega
  have cut := value_take_drop (β := β) r j
  rw [tl] at cut
  refine ⟨(sum β (r.drop j) x).2.toNat, ?_, by rw [List.length_append, tl, l]; omega, Limbs.append.2 ⟨hr.take j, L⟩⟩
  rw [value_append, tl]
  have p : β ^ r.length = β ^ j * β ^ (r.length - j) := by rw [← Nat.pow_add]; congr 1; omega
  rw [p]
  generalize β ^ j = A at *
  generalize β ^ (r.length - j) = B at *
  grind

/-! ## A longer number that is mostly zeros -/

/-- `sparse`'s loop: for each limb `x` of `a` that isn't 0, from the `i`-th on, `x` times `b` added where it goes (`add_mul`), and what goes above that
(`add_at`). -/
def sparseFrom (β : Nat) (b : List Nat) : Nat → List Nat → List Nat → List Nat
  | _, [], r => r
  | i, x :: xs, r =>
    if x = 0 then sparseFrom β b (i + 1) xs r else
      let s := addMul β [x] [0] ((r.drop i).take b.length) b
      sparseFrom β b (i + 1) xs (addAt β (r.take i ++ s.1 ++ r.drop (i + b.length)) (i + b.length) s.2)

/-- `sparse`: the products of the limbs of `a` that aren't 0 with `b`, from zeros. -/
def sparse (β : Nat) (a b : List Nat) : List Nat := sparseFrom β b 0 a (List.replicate (a.length + b.length) 0)

/-- `is_sparse`: `b` has 2 to 32 limbs, `a` four times as many or more, and fewer than one of eight limbs of `a` isn't 0. (Which way it chooses changes
nothing of what comes out: both are proved.) -/
def isSparse (a b : List Nat) : Bool :=
  2 ≤ b.length && b.length ≤ 32 && 4 * b.length ≤ a.length && 8 * (a.filter (· != 0)).length < a.length

/-- `sparseFrom_right`'s step, in numbers. -/
theorem sparse_step {V V' W S2 A B N K c T vb x : Nat} (r'v : V' + A * B * S2 = V + A * (vb * x)) (av : W + N * c = V' + A * B * S2)
    (rv : V + N * K = T * vb) : W + N * (K + c) = (T + A * x) * vb := by
  grind

theorem sparseFrom_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) (pos : 0 < b.length) :
    ∀ (xs : List Nat) (i : Nat) (r : List Nat), a.drop i = xs → i ≤ a.length → Limbs β r → r.length = a.length + b.length →
      (∃ K, value β r + β ^ (a.length + b.length) * K = value β (a.take i) * value β b) →
      ∃ K, value β (sparseFrom β b i xs r) + β ^ (a.length + b.length) * K = value β a * value β b
        ∧ (sparseFrom β b i xs r).length = a.length + b.length ∧ Limbs β (sparseFrom β b i xs r) := by
  have h0 : 0 < β := by omega
  intro xs
  induction xs with
  | nil =>
    intro i r e _ rL rl rv
    have : a.take i = a := List.take_of_length_le (by have := congrArg List.length e; simp at this; omega)
    rw [this] at rv
    exact ⟨rv.choose, rv.choose_spec, rl, rL⟩
  | cons x xs ih =>
    intro i r e il rL rl rv
    have ix : i < a.length := by have := congrArg List.length e; simp at this; omega
    have next : a.drop (i + 1) = xs := by rw [← List.drop_drop, e]; rfl
    have ax : a[i]? = some x := by rw [← List.head?_drop, e]; rfl
    have cut : a.take (i + 1) = a.take i ++ [x] := by rw [List.take_add_one, ax]; rfl
    have tl : (a.take i).length = i := by simp; omega
    have lx : x < β := ha x (List.mem_of_getElem? ax)
    simp only [sparseFrom]
    split
    · rename_i z
      refine ih (i + 1) r next (by omega) rL rl ?_
      obtain ⟨K, rv⟩ := rv
      refine ⟨K, ?_⟩
      rw [cut, value_append, tl, z]
      simp [value, rv]
    · rename_i z
      have rsl : ((r.drop i).take b.length).length = b.length := by simp; omega
      obtain ⟨sv, s1l, s2l, s1L, s2L⟩ := addMul_right (x := [x]) h0 (by simp) (Limbs.cons.2 ⟨lx, .nil⟩) (above := [0]) (rs := (r.drop i).take b.length)
        (as := b) rfl rsl (Limbs.cons.2 ⟨h0, .nil⟩) ((rL.drop _).take _) hb
      generalize addMul β [x] [0] ((r.drop i).take b.length) b = s at *
      simp only [value, Nat.mul_zero, Nat.add_zero] at sv
      rw [rsl] at sv s1l
      -- the row's limbs where they go
      have r'l : (r.take i ++ s.1 ++ r.drop (i + b.length)).length = a.length + b.length := by simp [s1l]; omega
      have r'L : Limbs β (r.take i ++ s.1 ++ r.drop (i + b.length)) := Limbs.append.2 ⟨Limbs.append.2 ⟨rL.take _, s1L⟩, rL.drop _⟩
      have r'v : value β (r.take i ++ s.1 ++ r.drop (i + b.length)) + β ^ i * β ^ b.length * value β s.2
          = value β r + β ^ i * (value β b * x) := by
        have c1 := value_take_drop (β := β) r i
        have c2 := value_take_drop (β := β) (r.drop i) b.length
        have ti : (r.take i).length = i := by simp; omega
        rw [ti] at c1
        rw [rsl, List.drop_drop] at c2
        rw [value_append, value_append, List.length_append, ti, s1l, Nat.pow_add, c1, c2]
        generalize β ^ i = A at *
        generalize β ^ b.length = B at *
        grind
      obtain ⟨c, av, al, aL⟩ := addAt_right hβ r'L s2L (j := i + b.length) (by rw [r'l]; omega) (by rw [r'l, s2l]; simp; omega)
      rw [r'l] at av al
      refine ih (i + 1) _ next (by omega) aL al ?_
      obtain ⟨K, rv⟩ := rv
      refine ⟨K + c, ?_⟩
      rw [cut, value_append, tl]
      simp only [value, Nat.mul_zero, Nat.add_zero]
      rw [show β ^ (i + b.length) = β ^ i * β ^ b.length from Nat.pow_add _ _ _] at av
      exact sparse_step r'v av rv

/-- **`sparse` is the product.** -/
theorem sparse_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) (pos : 0 < b.length) :
    value β (sparse β a b) = value β a * value β b ∧ (sparse β a b).length = a.length + b.length ∧ Limbs β (sparse β a b) := by
  have h0 : 0 < β := by omega
  obtain ⟨K, v, l, L⟩ := sparseFrom_right hβ ha hb pos a 0 (List.replicate (a.length + b.length) 0) rfl (by omega) (Limbs.zeros h0 _) (by simp)
    ⟨0, by simp [value_zeros, value]⟩
  refine ⟨?_, l, L⟩
  have lt := value_lt L
  rw [l] at lt
  have whole : value β a * value β b < β ^ (a.length + b.length) := by rw [Nat.pow_add]; exact Nat.mul_lt_mul'' (value_lt ha) (value_lt hb)
  simp only [sparse]
  generalize β ^ (a.length + b.length) = N at *
  have : K = 0 := by
    apply Decidable.byContradiction; intro c
    have : N * 1 ≤ N * K := Nat.mul_le_mul_left _ (by omega)
    omega
  subst this; omega

/-! ## Squares of more limbs -/

/-- `square`'s last pass: the limbs `t` doubled, and the squares, with one carry over both limbs of each. -/
def doubled (w : Nat) (a t : List Nat) : List Nat := (row (carryingAdd (2 ^ w)) false (shlFrom w 1 0 t).1 (squares (2 ^ w) a)).1

/-- **The last pass is the square,** where `t` is the sum of the products of two different limbs, a limb up. -/
theorem doubled_right {w : Nat} (hw : 0 < w) {a t : List Nat} (ha : Limbs (2 ^ w) a) (ht : Limbs (2 ^ w) t) (tl : t.length = 2 * a.length)
    (tv : value (2 ^ w) t = 2 ^ w * crossValue (2 ^ w) a) :
    value (2 ^ w) (doubled w a t) = value (2 ^ w) a * value (2 ^ w) a ∧ (doubled w a t).length = 2 * a.length ∧ Limbs (2 ^ w) (doubled w a t) := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  obtain ⟨sq, m, ls⟩ := squares_right ha
  simp only [doubled]
  obtain ⟨u0, k, lt, _⟩ := shlFrom_right (k := 1) hw ht hβ
  rw [tv, tl] at u0
  rw [tl] at k
  generalize shlFrom w 1 0 t = s at *
  obtain ⟨u, k', l'⟩ := row_add false (by omega) lt ls
  generalize row (carryingAdd (2 ^ w)) false s.1 (squares (2 ^ w) a) = r at *
  refine ⟨?_, by omega, l'⟩
  have room : value (2 ^ w) a * value (2 ^ w) a < (2 ^ w) ^ (2 * a.length) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul'' (value_lt ha) (value_lt ha)
  generalize 2 ^ w = β at *
  simp only [Nat.pow_one, Nat.zero_div, Nat.add_zero] at u0
  simp only [k, Bool.toNat_false, Nat.add_zero] at u
  have whole : value β r.1 + β ^ (2 * a.length) * (r.2.toNat + s.2) = value β a * value β a := by
    rw [← sq, Nat.mul_add]
    have : 2 * β * crossValue β a = β * crossValue β a * 2 := by grind
    omega
  have none : r.2.toNat + s.2 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have : β ^ (2 * a.length) * 1 ≤ β ^ (2 * a.length) * (r.2.toNat + s.2) := Nat.mul_le_mul_left _ pos
    omega
  rw [none] at whole
  simpa using whole

/-- The products of two different limbs of one number after another: those of each, and those of a limb of the first with one of the second. -/
theorem crossValue_append {β : Nat} (x ys : List Nat) (hx : x ≠ []) :
    crossValue β (x ++ ys) = crossValue β x + β ^ (x.length - 1) * value β x * value β ys + β ^ (2 * x.length) * crossValue β ys := by
  induction x with
  | nil => exact absurd rfl hx
  | cons y zs ih =>
    cases zs with
    | nil => simp [crossValue, value]; grind
    | cons z zs =>
      have := ih (by simp)
      simp only [List.cons_append, crossValue, List.length_cons] at this ⊢
      have e1 : value β (z :: (zs ++ ys)) = z + β * (value β zs + β ^ zs.length * value β ys) := by rw [value, value_append]
      have e2 : value β (zs ++ ys) = value β zs + β ^ zs.length * value β ys := value_append _ _
      have e3 : value β (y :: z :: zs) = y + β * (z + β * value β zs) := rfl
      have e4 : value β (z :: zs) = z + β * value β zs := rfl
      have p1 : β ^ (zs.length + 1 - 1) = β ^ zs.length := by simp
      have p2 : β ^ (zs.length + 1 + 1 - 1) = β * β ^ zs.length := by rw [show zs.length + 1 + 1 - 1 = zs.length + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have p3 : β ^ (2 * (zs.length + 1 + 1)) = β ^ 2 * β ^ (2 * (zs.length + 1)) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e2, p1] at this
      rw [e1, e3, e4, e2, p2, p3]
      rw [e4] at this
      generalize β ^ zs.length = P at *
      generalize β ^ (2 * (zs.length + 1)) = Q at *
      generalize crossValue β (zs ++ ys) = C at *
      grind

/-- The four limbs from the `4i`-th on, and the limbs above them. -/
def four (a : List Nat) (i : Nat) : List Nat := (a.drop (4 * i)).take 4
def above (a : List Nat) (i : Nat) : List Nat := a.drop (4 * i + 4)

/-- `square`'s first loop, up to the `i`-th four: their products with the limbs above them (`by_hand`), from the limb `8i + 4` on. -/
def rects (β : Nat) (a : List Nat) : Nat → List Nat → List Nat
  | 0, r => r
  | i + 1, r =>
    let r := rects β a i r
    if above a i = [] then r else
      r.take (8 * i + 4) ++ byHand β (four a i) (List.replicate 4 0) (above a i) ((r.drop (8 * i + 4)).take (above a i).length)
        ++ r.drop (8 * i + 4 + (above a i).length + 4)

/-- `square`'s second loop: the products of each four with each other, added from the limb `8i + 1` on. -/
def triangles (β : Nat) (a : List Nat) : Nat → List Nat → List Nat
  | 0, r => r
  | i + 1, r =>
    let r := triangles β a i r
    r.take (8 * i + 1) ++ (sum β (r.drop (8 * i + 1)) (crossFrom β (four a i) (List.replicate 3 0))).1

/-- `square`'s last two or three limbs, past the fours: their products with each other. -/
def restPairs (β : Nat) (a : List Nat) (k : Nat) (r : List Nat) : List Nat :=
  match a.drop (4 * k) with
  | [x, y] => r.take (8 * k + 1) ++ (sum β (r.drop (8 * k + 1)) [x * y % β, x * y / β]).1
  | [x, y, z] => r.take (8 * k + 1) ++ (sum β (r.drop (8 * k + 1)) (crossFrom β [x, y, z] (List.replicate 2 0))).1
  | _ => r


/-- What `rects` adds up to the `i`-th four. -/
def rectSum (β : Nat) (a : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => rectSum β a i + β ^ (8 * i + 4) * value β (four a i) * value β (above a i)

theorem four_length {a : List Nat} {i : Nat} (h : 4 * i + 4 ≤ a.length) : (four a i).length = 4 := by simp [four]; omega
theorem above_length (a : List Nat) (i : Nat) : (above a i).length = a.length - (4 * i + 4) := by simp [above]

/-- `rects` adds the products of the fours with the limbs above them, each where it goes, and leaves the limbs above the last one 0. -/
theorem rects_right {β : Nat} (hβ : 1 < β) {a : List Nat} (ha : Limbs β a) (i : Nat) (hi : 4 * i ≤ a.length) :
    value β (rects β a i (List.replicate (2 * a.length) 0)) = rectSum β a i
      ∧ (rects β a i (List.replicate (2 * a.length) 0)).length = 2 * a.length
      ∧ Limbs β (rects β a i (List.replicate (2 * a.length) 0))
      ∧ (rects β a i (List.replicate (2 * a.length) 0)).drop (a.length + 4 * i) = List.replicate (a.length - 4 * i) 0 := by
  have h0 : 0 < β := by omega
  induction i with
  | zero => simp [rects, rectSum, value_zeros, Limbs.zeros h0]; omega
  | succ i ih =>
    obtain ⟨v, l, L, z⟩ := ih (by omega)
    simp only [rects, rectSum]
    generalize rects β a i (List.replicate (2 * a.length) 0) = r at *
    split
    · rename_i e
      refine ⟨by simp [e, value, v], l, L, ?_⟩
      have : r.drop (a.length + 4 * (i + 1)) = (r.drop (a.length + 4 * i)).drop 4 := by
        rw [List.drop_drop]; exact congrArg (List.drop · r) (by omega)
      rw [this, z, List.drop_replicate]
      all_goals (congr 1 <;> omega)
    · rename_i e
      have al := above_length a i
      have pos : 1 ≤ (above a i).length := by
        cases h : above a i with
        | nil => exact absurd h e
        | cons _ _ => simp
      have fl := four_length (a := a) (i := i) (by omega)
      have fL : Limbs β (four a i) := (ha.drop _).take _
      have aL : Limbs β (above a i) := ha.drop _
      have rsl : ((r.drop (8 * i + 4)).take (above a i).length).length = (above a i).length := by simp; omega
      obtain ⟨bv, bl, bL⟩ := byHand_right fL (by omega) (Limbs.zeros h0 4) (by simp [fl]) aL ((L.drop _).take _) rsl
      rw [value_zeros, Nat.add_zero] at bv
      generalize byHand β (four a i) (List.replicate 4 0) (above a i) ((r.drop (8 * i + 4)).take (above a i).length) = B at *
      -- the limbs of `r` from `8i + 4` on are those that the product adds to, and zeros
      have cut := value_take_drop (β := β) r (8 * i + 4)
      have tl : (r.take (8 * i + 4)).length = 8 * i + 4 := by simp; omega
      rw [tl] at cut
      have cut' := value_take_drop (β := β) (r.drop (8 * i + 4)) (above a i).length
      have dd : (r.drop (8 * i + 4)).drop (above a i).length = r.drop (a.length + 4 * i) := by
        rw [List.drop_drop]; exact congrArg (List.drop · r) (by omega)
      rw [dd, z, value_zeros, Nat.mul_zero, Nat.add_zero] at cut'
      have high : r.drop (8 * i + 4 + (above a i).length + 4) = List.replicate (a.length - 4 * (i + 1)) 0 := by
        have : r.drop (8 * i + 4 + (above a i).length + 4) = (r.drop (a.length + 4 * i)).drop 4 := by
          rw [List.drop_drop]; exact congrArg (List.drop · r) (by omega)
        rw [this, z, List.drop_replicate]
        all_goals (congr 1 <;> omega)
      have tb : (r.take (8 * i + 4) ++ B).length = a.length + 4 * (i + 1) := by rw [List.length_append, tl, bl, fl]; omega
      rw [high]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [value_append, value_zeros, Nat.mul_zero, Nat.add_zero, value_append, tl, bv, ← v, cut, cut']
        grind
      · rw [List.length_append, tb, List.length_replicate]; omega
      · exact Limbs.append.2 ⟨Limbs.append.2 ⟨L.take _, bL⟩, Limbs.zeros h0 _⟩
      · rw [List.drop_append_of_le_length (by omega), ← tb, List.drop_length, List.nil_append]

/-- `square`: the products of two different limbs, four limbs at a time, and the last pass. -/
def squareFours (w : Nat) (a : List Nat) : List Nat :=
  let k := a.length / 4
  doubled w a (restPairs (2 ^ w) a k (triangles (2 ^ w) a k (rects (2 ^ w) a k (List.replicate (2 * a.length) 0))))


/-- What `triangles` adds up to the `i`-th four. -/
def triSum (β : Nat) (a : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => triSum β a i + β ^ (8 * i + 1) * crossValue β (four a i)

/-- `triangles` adds the products of each four with each other where they go, modulo `β^n` for the `n` limbs of `r`. -/
theorem triangles_right {β : Nat} (hβ : 1 < β) {a : List Nat} (ha : Limbs β a) {r : List Nat} (hr : Limbs β r) (rl : r.length = 2 * a.length)
    (i : Nat) (hi : 4 * i ≤ a.length) :
    ∃ K, value β (triangles β a i r) + β ^ r.length * K = value β r + triSum β a i
      ∧ (triangles β a i r).length = r.length ∧ Limbs β (triangles β a i r) := by
  have h0 : 0 < β := by omega
  induction i with
  | zero => exact ⟨0, by simp [triangles, triSum], rfl, hr⟩
  | succ i ih =>
    obtain ⟨K, v, l, L⟩ := ih (by omega)
    simp only [triangles, triSum]
    generalize triangles β a i r = t at *
    have fl := four_length (a := a) (i := i) (by omega)
    obtain ⟨cv, cl, cL⟩ := crossFrom_right (β := β) (four a i) ((ha.drop _).take _) (Limbs.zeros h0 3) (by simp [fl])
    rw [value_zeros, Nat.zero_add] at cv
    rw [fl] at cl
    have dl : (t.drop (8 * i + 1)).length = r.length - (8 * i + 1) := by simp; omega
    obtain ⟨sv, sl, sL⟩ := sum_right hβ (by omega) (L.drop (8 * i + 1)) cL
    rw [dl, cv] at sv
    have cut := value_take_drop (β := β) t (8 * i + 1)
    have tl : (t.take (8 * i + 1)).length = 8 * i + 1 := by simp; omega
    rw [tl] at cut
    have p : β ^ r.length = β ^ (8 * i + 1) * β ^ (r.length - (8 * i + 1)) := by rw [← Nat.pow_add]; congr 1; omega
    refine ⟨K + (sum β (t.drop (8 * i + 1)) (crossFrom β (four a i) (List.replicate 3 0))).2.toNat, ?_, ?_, Limbs.append.2 ⟨L.take _, sL⟩⟩
    · rw [value_append, tl]
      rw [p] at v ⊢
      generalize β ^ (8 * i + 1) = A at *
      generalize β ^ (r.length - (8 * i + 1)) = B at *
      grind
    · rw [List.length_append, tl, sl, dl]; omega

/-- `restPairs` adds the products of the last limbs with each other where they go, modulo `β^n` for the `n` limbs of `r`. -/
theorem restPairs_right {β : Nat} (hβ : 1 < β) {a : List Nat} (ha : Limbs β a) {r : List Nat} (hr : Limbs β r) (rl : r.length = 2 * a.length) :
    ∃ K, value β (restPairs β a (a.length / 4) r) + β ^ r.length * K
        = value β r + β ^ (8 * (a.length / 4) + 1) * crossValue β (a.drop (4 * (a.length / 4)))
      ∧ (restPairs β a (a.length / 4) r).length = r.length ∧ Limbs β (restPairs β a (a.length / 4) r) := by
  have h0 : 0 < β := by omega
  generalize hk : a.length / 4 = k
  have dl : (a.drop (4 * k)).length = a.length - 4 * k := by simp
  have small : a.length - 4 * k < 4 := by omega
  have rl' : (r.drop (8 * k + 1)).length = r.length - (8 * k + 1) := by simp
  have tl : (r.take (8 * k + 1)).length = 8 * k + 1 ∨ a.length - 4 * k < 2 := by
    by_cases h : a.length - 4 * k < 2
    · exact .inr h
    · left; simp; omega
  have cut := value_take_drop (β := β) r (8 * k + 1)
  have dL : Limbs β (a.drop (4 * k)) := ha.drop _
  simp only [restPairs]
  split
  · rename_i x y e
    rw [e] at dl dL
    have tl : (r.take (8 * k + 1)).length = 8 * k + 1 := by
      have : a.length - 4 * k = 2 := by simpa using dl.symm
      rw [List.length_take]; omega
    rw [tl] at cut
    obtain ⟨lx, ly⟩ : x < β ∧ y < β := by have := Limbs.cons.1 dL; exact ⟨this.1, (Limbs.cons.1 this.2).1⟩
    have hi : x * y / β < β := by rw [Nat.div_lt_iff_lt_mul h0]; exact Nat.mul_lt_mul'' lx ly
    have two : a.length - 4 * k = 2 := by simpa using dl.symm
    obtain ⟨sv, sl, sL⟩ := sum_right hβ (b := [x * y % β, x * y / β]) (by rw [rl']; simp only [List.length_cons, List.length_nil]; omega) (hr.drop _)
      (Limbs.cons.2 ⟨Nat.mod_lt _ h0, Limbs.cons.2 ⟨hi, .nil⟩⟩)
    rw [rl'] at sv
    have xy : value β [x * y % β, x * y / β] = crossValue β [x, y] := by
      simp only [value, crossValue, Nat.mul_zero, Nat.add_zero]; have := Nat.mod_add_div (x * y) β; grind
    rw [xy] at sv
    have p : β ^ r.length = β ^ (8 * k + 1) * β ^ (r.length - (8 * k + 1)) := by rw [← Nat.pow_add]; congr 1; omega
    refine ⟨(sum β (r.drop (8 * k + 1)) [x * y % β, x * y / β]).2.toNat, ?_, ?_, Limbs.append.2 ⟨hr.take _, sL⟩⟩
    · rw [value_append, tl, p]
      generalize β ^ (8 * k + 1) = A at *
      generalize β ^ (r.length - (8 * k + 1)) = B at *
      grind
    · rw [List.length_append, tl, sl, rl']; omega
  · rename_i x y z e
    rw [e] at dl dL
    have three : a.length - 4 * k = 3 := by simpa using dl.symm
    have tl : (r.take (8 * k + 1)).length = 8 * k + 1 := by rw [List.length_take]; omega
    rw [tl] at cut
    obtain ⟨cv, cl, cL⟩ := crossFrom_right (β := β) [x, y, z] dL (Limbs.zeros h0 2) (by simp)
    rw [value_zeros, Nat.zero_add] at cv
    have cl' : (crossFrom β [x, y, z] (List.replicate 2 0)).length = 4 := by rw [cl]; rfl
    obtain ⟨sv, sl, sL⟩ := sum_right hβ (by rw [cl', rl']; omega) (hr.drop (8 * k + 1)) cL
    rw [rl', cv] at sv
    have p : β ^ r.length = β ^ (8 * k + 1) * β ^ (r.length - (8 * k + 1)) := by rw [← Nat.pow_add]; congr 1; omega
    refine ⟨(sum β (r.drop (8 * k + 1)) (crossFrom β [x, y, z] (List.replicate 2 0))).2.toNat, ?_, ?_, Limbs.append.2 ⟨hr.take _, sL⟩⟩
    · rw [value_append, tl, p]
      generalize β ^ (8 * k + 1) = A at *
      generalize β ^ (r.length - (8 * k + 1)) = B at *
      grind
    · rw [List.length_append, tl, sl, rl']; omega
  · rename_i ne2 ne3
    refine ⟨0, ?_, rfl, hr⟩
    have : crossValue β (a.drop (4 * k)) = 0 := by
      match h : a.drop (4 * k) with
      | [] => rfl
      | [x] => simp [crossValue, value]
      | [x, y] => exact absurd h (ne2 x y)
      | [x, y, z] => exact absurd h (ne3 x y z)
      | _ :: _ :: _ :: _ :: _ => rw [h] at dl; simp at dl; omega
    rw [this]; simp

/-- The products of two different limbs, by fours: those of each four with the limbs above it, those of each four with each other, and those of the last
limbs with each other. -/
theorem cross_by_fours {β : Nat} (a : List Nat) (j : Nat) (hj : 4 * j ≤ a.length) :
    β * crossValue β a = rectSum β a j + triSum β a j + β ^ (8 * j + 1) * crossValue β (a.drop (4 * j)) := by
  induction j with
  | zero => simp [rectSum, triSum]
  | succ j ih =>
    have := ih (by omega)
    simp only [rectSum, triSum]
    have split : a.drop (4 * j) = four a j ++ above a j := by simp only [four, above]; rw [← List.drop_drop, List.take_append_drop]
    have fl := four_length (a := a) (i := j) (by omega)
    have ca := crossValue_append (β := β) (four a j) (above a j) (by intro e; rw [e] at fl; simp at fl)
    rw [fl] at ca
    rw [← split] at ca
    have ad : above a j = a.drop (4 * (j + 1)) := by simp only [above]; congr 1
    rw [ad] at ca
    rw [ca] at this
    have p1 : β ^ (8 * (j + 1) + 1) = β ^ (8 * j + 1) * β ^ 8 := by rw [show 8 * (j + 1) + 1 = (8 * j + 1) + 8 by omega, Nat.pow_add]
    have p2 : β ^ (8 * j + 4) = β ^ (8 * j + 1) * β ^ 3 := by rw [show 8 * j + 4 = (8 * j + 1) + 3 by omega, Nat.pow_add]
    rw [p1, p2, ← ad]
    rw [← ad] at this
    simp only [show (4 : Nat) - 1 = 3 from rfl, show 2 * 4 = 8 from rfl] at this
    generalize β ^ (8 * j + 1) = P at *
    grind

/-- **`square` is the square,** of a number of any length. -/
theorem squareFours_right {w : Nat} (hw : 0 < w) {a : List Nat} (ha : Limbs (2 ^ w) a) :
    value (2 ^ w) (squareFours w a) = value (2 ^ w) a * value (2 ^ w) a ∧ (squareFours w a).length = 2 * a.length
      ∧ Limbs (2 ^ w) (squareFours w a) := by
  have hβ : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  have hk : 4 * (a.length / 4) ≤ a.length := by omega
  simp only [squareFours]
  obtain ⟨rv, rl, rL, _⟩ := rects_right hβ ha (a.length / 4) hk
  generalize rects (2 ^ w) a (a.length / 4) (List.replicate (2 * a.length) 0) = r at *
  obtain ⟨K, tv, tl, tL⟩ := triangles_right hβ ha rL rl (a.length / 4) hk
  generalize triangles (2 ^ w) a (a.length / 4) r = t at *
  obtain ⟨K', pv, pl, pL⟩ := restPairs_right hβ ha tL (by omega)
  generalize restPairs (2 ^ w) a (a.length / 4) t = u at *
  have cv := cross_by_fours (β := 2 ^ w) a (a.length / 4) hk
  -- all of it is the products of two different limbs, a limb up; and it's below `β^(2n)`, so nothing went above
  obtain ⟨sq, _, _⟩ := squares_right ha
  have room : value (2 ^ w) a * value (2 ^ w) a < (2 ^ w) ^ (2 * a.length) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul'' (value_lt ha) (value_lt ha)
  have ul := value_lt pL
  rw [pl, tl, rl] at ul
  rw [tl, rl] at pv
  rw [rl] at tv
  have exact : value (2 ^ w) u = 2 ^ w * crossValue (2 ^ w) a := by
    generalize (2 ^ w) ^ (2 * a.length) = N at *
    generalize 2 ^ w = β at *
    have : K + K' = 0 := by
      apply Decidable.byContradiction; intro c
      have : N * 1 ≤ N * (K + K') := Nat.mul_le_mul_left _ (by omega)
      grind
    grind
  exact doubled_right hw ha pL (by rw [pl, tl, rl]) exact

/-! ## All of them -/

/-- Where one way takes over from another, and how many limbs of the shorter number a row of the schoolbook takes: they choose among ways that are each
proved, so any numbers do, but for Karatsuba's from 10 limbs on, below which a number has no parts to cut. `knownFrom` to `knownTo` are the lengths that have
a function of their own for two numbers of one length (`of_length`), and from `halves` on that one's product is Karatsuba's: from 2 or more. -/
structure Limits where
  karatsuba : Nat
  karatsubaSquare : Nat
  toom3 : Nat
  toom3Square : Nat
  toom4 : Nat
  toom6 : Nat
  toom6Square : Nat
  toom42 : Nat
  toom42Longer : Nat
  toom32 : Nat
  toom43 : Nat
  toom53 : Nat
  toom63 : Nat
  toom63Over42 : Nat
  toom63NearAThird : Nat
  toom54 : Nat
  toom54Below : Nat
  rows : Nat
  knownFrom : Nat
  knownTo : Nat
  halves : Nat

/-- `by_known_length`'s question: whether two numbers have one length, and one that has a function of its own. -/
def oneKnownLength (θ : Limits) (a b : List Nat) : Bool := a.length == b.length && decide (θ.knownFrom ≤ a.length ∧ a.length ≤ θ.knownTo)

theorem oneKnownLength_length {θ : Limits} {a b : List Nat} (h : oneKnownLength θ a b = true) : a.length = b.length := by
  simp only [oneKnownLength, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- `times_limb`'s loop: each limb's product with the high half of the one before; the low half is the answer's limb, the high half goes on. -/
def timesRow (β y : Nat) : (high : Nat) → List Nat → List Nat × Nat
  | high, [] => ([], high)
  | high, x :: xs => ((x * y + high) % β :: (timesRow β y ((x * y + high) / β) xs).1, (timesRow β y ((x * y + high) / β) xs).2)

theorem timesRow_right {β y : Nat} (hy : y < β) {xs : List Nat} (hx : Limbs β xs) {high : Nat} (hh : high < β) :
    value β (timesRow β y high xs).1 + β ^ xs.length * (timesRow β y high xs).2 = value β xs * y + high
      ∧ (timesRow β y high xs).1.length = xs.length ∧ Limbs β (timesRow β y high xs).1 ∧ (timesRow β y high xs).2 < β := by
  have hβ : 0 < β := by omega
  induction xs generalizing high with
  | nil => exact ⟨by simp [timesRow, value], rfl, .nil, hh⟩
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    have small : x * y + high < β * β := by
      have : x * y ≤ (β - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : (β - 1) * (β - 1) + (β - 1) < β * β := by
        rcases β with _ | b
        · omega
        · simp only [Nat.add_sub_cancel]; rw [Nat.succ_mul, Nat.mul_succ]; omega
      omega
    have hp : (x * y + high) / β < β := by rw [Nat.div_lt_iff_lt_mul hβ]; exact small
    obtain ⟨v, l, L, t⟩ := ih lxs hp
    refine ⟨?_, by simp [timesRow, l], Limbs.cons.2 ⟨Nat.mod_lt _ hβ, L⟩, t⟩
    simp only [timesRow, value, List.length_cons, Nat.pow_succ]
    have dm := Nat.mod_add_div (x * y + high) β
    generalize (timesRow β y ((x * y + high) / β) xs).1 = rest at *
    generalize (timesRow β y ((x * y + high) / β) xs).2 = top at *
    generalize β ^ xs.length = P at *
    generalize (x * y + high) % β = lo at *
    generalize (x * y + high) / β = hi at *
    grind

/-- `times_limb`: a number times one limb (`timesRow`), and the last high half above it. -/
def timesLimb (β y : Nat) (xs : List Nat) : List Nat := (timesRow β y 0 xs).1 ++ [(timesRow β y 0 xs).2]

/-- **`times_limb` is the product.** -/
theorem timesLimb_right {β y : Nat} (hy : y < β) {xs : List Nat} (hx : Limbs β xs) :
    value β (timesLimb β y xs) = value β xs * y ∧ (timesLimb β y xs).length = xs.length + 1 ∧ Limbs β (timesLimb β y xs) := by
  obtain ⟨v, l, L, t⟩ := timesRow_right hy hx (by omega : 0 < β)
  refine ⟨?_, by simp [timesLimb, l], Limbs.append.2 ⟨L, Limbs.cons.2 ⟨t, .nil⟩⟩⟩
  rw [timesLimb, value_append, l]; simp only [value, Nat.mul_zero, Nat.add_zero] at v ⊢; omega

/-- `product_into` and `mul_mag_into`: the longer number first; the transform where it takes over (`takes`, `transform`), and else
`write_short_product`: a number by one limb (`times_limb`), two numbers of one length that has a function of its own by that (`known`: `of_length`), and by
the shorter one's length (`write_by_length`) a square of up to twelve limbs by hand, a longer number that is mostly zeros by its other limbs, a shorter one of
up to eight limbs by hand, the schoolbook below Karatsuba's limit, a square below its own, and else `longer` (`multiply`), given whether both numbers are
one. -/
def mulMag (w : Nat) (θ : Limits) (takes : List Nat → List Nat → Bool) (transform known : List Nat → List Nat → List Nat)
    (longer : Bool → List Nat → List Nat → List Nat) (same : Bool) (xs ys : List Nat) : List Nat :=
  if xs = [] ∨ ys = [] then [] else
  let (a, b) := if ys.length ≤ xs.length then (xs, ys) else (ys, xs)
  norm (
    if takes a b then transform a b
    else if b.length = 1 then timesLimb (2 ^ w) (b.headD 0) a
    else if same = false ∧ 6 ≤ b.length ∧ oneKnownLength θ a b = true then known a b
    else if same = true ∧ 2 ≤ a.length ∧ a.length ≤ 12 then squareHand w a
    else if 32 ≤ a.length ∧ isSparse a b = true then sparse (2 ^ w) a b
    else if b.length ≤ 8 then byHand (2 ^ w) b (List.replicate b.length 0) a (List.replicate a.length 0)
    else if b.length < θ.karatsuba ∧ same = false then school (2 ^ w) θ.rows a b
    else if same = true ∧ a.length < θ.karatsubaSquare then squareFours w a
    else longer same a b)

/-- **`mul_mag` is the product,** given a transform and a `longer` that are, and a `known` that is for two numbers of one length. -/
theorem mulMag_right {w : Nat} (hw : 0 < w) {θ : Limits} (hr : 0 < θ.rows) {takes : List Nat → List Nat → Bool}
    {transform known : List Nat → List Nat → List Nat}
    (ht : ∀ a b, Limbs (2 ^ w) a → Limbs (2 ^ w) b → value (2 ^ w) (transform a b) = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) (transform a b))
    (hk : ∀ a b, Limbs (2 ^ w) a → Limbs (2 ^ w) b → a.length = b.length →
      value (2 ^ w) (known a b) = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) (known a b))
    {longer : Bool → List Nat → List Nat → List Nat}
    (hl : ∀ s a b, (s = true → a = b) → Limbs (2 ^ w) a → Limbs (2 ^ w) b → b.length ≤ a.length →
      value (2 ^ w) (longer s a b) = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) (longer s a b))
    {same : Bool} {xs ys : List Nat} (hs : same = true → xs = ys) (hx : Limbs (2 ^ w) xs) (hy : Limbs (2 ^ w) ys) :
    value (2 ^ w) (mulMag w θ takes transform known longer same xs ys) = value (2 ^ w) xs * value (2 ^ w) ys
      ∧ Limbs (2 ^ w) (mulMag w θ takes transform known longer same xs ys) ∧ Normal (mulMag w θ takes transform known longer same xs ys) := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  rw [mulMag]
  split
  · rename_i h
    refine ⟨?_, .nil, by simp [Normal]⟩
    rcases h with h | h <;> subst h <;> simp [value]
  · rename_i h
    have key : ∀ a b : List Nat, (same = true → a = b) → Limbs (2 ^ w) a → Limbs (2 ^ w) b → a ≠ [] → b ≠ [] → b.length ≤ a.length →
        let r := if takes a b then transform a b
          else if b.length = 1 then timesLimb (2 ^ w) (b.headD 0) a
          else if same = false ∧ 6 ≤ b.length ∧ oneKnownLength θ a b = true then known a b
          else if same = true ∧ 2 ≤ a.length ∧ a.length ≤ 12 then squareHand w a
          else if 32 ≤ a.length ∧ isSparse a b = true then sparse (2 ^ w) a b
          else if b.length ≤ 8 then byHand (2 ^ w) b (List.replicate b.length 0) a (List.replicate a.length 0)
          else if b.length < θ.karatsuba ∧ same = false then school (2 ^ w) θ.rows a b
          else if same = true ∧ a.length < θ.karatsubaSquare then squareFours w a
          else longer same a b
        value (2 ^ w) r = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) r := by
      intro a b hs ha hb na nb bl
      have pa := List.length_pos_iff.2 na
      have pb := List.length_pos_iff.2 nb
      simp only
      split
      · exact ht a b ha hb
      split
      · rename_i c
        obtain ⟨y, rfl⟩ : ∃ y, b = [y] := match b, c with | [y], _ => ⟨y, rfl⟩
        obtain ⟨v, _, l⟩ := timesLimb_right (Limbs.cons.1 hb).1 ha
        exact ⟨by show value (2 ^ w) (timesLimb (2 ^ w) y a) = _; rw [v]; simp [value], l⟩
      split
      · rename_i c; exact hk a b ha hb (oneKnownLength_length c.2.2)
      split
      · rename_i _ c
        obtain rfl := hs c.1
        obtain ⟨v, _, l⟩ := squareHand_right hw ha pa
        exact ⟨v, l⟩
      split
      · obtain ⟨v, _, l⟩ := sparse_right h1 ha hb pb
        exact ⟨v, l⟩
      split
      · obtain ⟨v, _, l⟩ := byHand_right hb pb (Limbs.zeros hβ b.length) (by simp) ha (Limbs.zeros hβ a.length) (by simp)
        exact ⟨by rw [v, value_zeros, value_zeros, Nat.mul_comm]; omega, l⟩
      split
      · obtain ⟨v, _, l⟩ := school_right hr hβ ha hb
        exact ⟨v, l⟩
      split
      · rename_i c
        obtain rfl := hs c.1
        obtain ⟨v, _, l⟩ := squareFours_right hw ha
        exact ⟨v, l⟩
      · exact hl same a b hs ha hb bl
    simp only [not_or] at h
    split
    rename_i a b e
    split at e
    · rename_i le
      cases e
      obtain ⟨v, l⟩ := key xs ys hs hx hy h.1 h.2 le
      exact ⟨by rw [value_norm, v], l.norm, norm_normal _⟩
    · rename_i le
      cases e
      obtain ⟨v, l⟩ := key ys xs (fun c => (hs c).symm) hy hx h.2 h.1 (by omega)
      exact ⟨by rw [value_norm, v, Nat.mul_comm], l.norm, norm_normal _⟩

end BigNumbers

import BigNumbers.Shifts
import BigNumbers.Sums

/-!
# Products by hand

`by_hand` is the schoolbook's product, a row for each limb of the one number: the row's products with the limbs of the other one, whose low halves are
added to the high ones of those before them, and then the rows before are added. `school` takes eight limbs of the shorter number at a time. A square has
the products of two different limbs once, doubled, and each limb's square.

Longer products (Karatsuba's, Toom and Cook's, a transform's) and squares of more than twelve limbs are what they were, and are taken for the product.

| here | in the code | as read |
|---|---|---|
| `byHand` | `engines/slean-base/src/mag/mul.rs` `by_hand` | `e43874f3` |
| `byHand` | `engines/slean-base/src/mag/mul.rs` `few` | `68f4d594` |
| `schoolFrom` | `engines/slean-base/src/mag/mul.rs` `school` | `a2f85573` |
| `addRow` | `engines/slean-base/src/mag/mul.rs` `add_row` | `497e198d` |
| `squareHand` | `engines/slean-base/src/mag/mul.rs` `few_squared` | `8d533e49` |
| `squareHand` | `engines/slean-base/src/mag/mul.rs` `some_squared` | `1247d6aa` |
| `mulMag` | `engines/slean-base/src/mag/mul.rs` `write_short_product` | `3bb95520` |
| `mulMag` | `engines/slean-base/src/mag/mul.rs` `product_into` | `5fa5e7b1` |
| `mulMag` | `engines/slean-base/src/mag.rs` `mul_mag_into` | `e9b0a59a` |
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

/-! ## All of them -/

/-- `mul_mag_into`: by the length of the shorter number, and whether it's the longer one, too (`same`). `longer` stands for what's taken for the product. -/
def mulMag (w : Nat) (longer : List Nat → List Nat → List Nat) (same : Bool) (xs ys : List Nat) : List Nat :=
  if xs = [] ∨ ys = [] then [] else
  let (a, b) := if ys.length ≤ xs.length then (xs, ys) else (ys, xs)
  norm (
    if same ∧ 2 ≤ a.length ∧ a.length ≤ 12 then squareHand w a
    else if b.length ≤ 8 then byHand (2 ^ w) b (List.replicate b.length 0) a (List.replicate a.length 0)
    else if b.length < 28 ∧ ¬ same then schoolFrom (2 ^ w) 8 a (List.replicate a.length 0) b
    else longer a b)

/-- **`mul_mag` is the product.** -/
theorem mulMag_right {w : Nat} (hw : 0 < w) {longer : List Nat → List Nat → List Nat}
    (hl : ∀ a b, Limbs (2 ^ w) a → Limbs (2 ^ w) b → value (2 ^ w) (longer a b) = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) (longer a b))
    {same : Bool} {xs ys : List Nat} (hs : same = true → xs = ys) (hx : Limbs (2 ^ w) xs) (hy : Limbs (2 ^ w) ys) :
    value (2 ^ w) (mulMag w longer same xs ys) = value (2 ^ w) xs * value (2 ^ w) ys ∧ Limbs (2 ^ w) (mulMag w longer same xs ys)
      ∧ Normal (mulMag w longer same xs ys) := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [mulMag]
  split
  · rename_i h
    refine ⟨?_, .nil, by simp [Normal]⟩
    rcases h with h | h <;> subst h <;> simp [value]
  · rename_i h
    have key : ∀ a b : List Nat, (same = true → a = b) → Limbs (2 ^ w) a → Limbs (2 ^ w) b → a ≠ [] → b ≠ [] →
        let r := if same ∧ 2 ≤ a.length ∧ a.length ≤ 12 then squareHand w a
          else if b.length ≤ 8 then byHand (2 ^ w) b (List.replicate b.length 0) a (List.replicate a.length 0)
          else if b.length < 28 ∧ ¬ same then schoolFrom (2 ^ w) 8 a (List.replicate a.length 0) b
          else longer a b
        value (2 ^ w) r = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) r := by
      intro a b hs ha hb na nb
      have pa := List.length_pos_iff.2 na
      have pb := List.length_pos_iff.2 nb
      simp only
      split
      · rename_i c
        obtain rfl := hs c.1
        obtain ⟨v, _, l⟩ := squareHand_right hw ha pa
        exact ⟨v, l⟩
      · split
        · obtain ⟨v, _, l⟩ := byHand_right hb pb (Limbs.zeros hβ b.length) (by simp) ha (Limbs.zeros hβ a.length) (by simp)
          exact ⟨by rw [v, value_zeros, value_zeros, Nat.mul_comm]; omega, l⟩
        · split
          · obtain ⟨v, _, l⟩ := schoolFrom_right (rows := 8) (by decide) hβ ha (Limbs.zeros hβ a.length) hb (by simp)
            exact ⟨by rw [v, value_zeros]; omega, l⟩
          · exact hl a b ha hb
    simp only [not_or] at h
    split
    rename_i a b e
    split at e
    · cases e
      obtain ⟨v, l⟩ := key xs ys hs hx hy h.1 h.2
      exact ⟨by rw [value_norm, v], l.norm, norm_normal _⟩
    · cases e
      obtain ⟨v, l⟩ := key ys xs (fun c => (hs c).symm) hy hx h.2 h.1
      exact ⟨by rw [value_norm, v, Nat.mul_comm], l.norm, norm_normal _⟩

end BigNumbers

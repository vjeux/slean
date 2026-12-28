import BigNumbers.Products

/-!
# Karatsuba's product

`karatsuba` multiplies by three products of half the length: of the low halves, of the high halves, and of the halves' differences (GMP's manual,
"Karatsuba Multiplication"). The differences are taken in the order that makes them above 0 (`distance`), and the middle term is added with the sum of
the first product's high half and the second one's low half taken once. What it calls for the three products is a parameter here, `mul`: whatever it
is, if it gives the products, `karatsuba` gives the product (`karatsuba_right`).

`of_length` is the product of two numbers of one length that the compiler knows: the schoolbook's up to eleven limbs, and Karatsuba's from there on, which
asks the function of the halves' length for its three products. A square is the same with a square's short ways, up to twice the longest length that has a
function, and by halves from another limit on (`ofLength_right`: for any two numbers of one length, whichever lengths have such a function).

`by_pieces` multiplies a number twice as long as the other one or longer by pieces of that one's length, each product added where it goes
(`byPieces_right`), and `multiply` chooses among the ways by the shorter number's length and the shape (`multiply_right`), for any limits. Toom and Cook's
ways are parameters of it here, `toom3` and the others, proved in `Toom.lean`. (Where the code finds the two numbers of a product to be one slice, it
takes a square's way, which gives the same limbs as any other: each is proved.)

| here | in the code | as read |
|---|---|---|
| `distance` | `engines/slean-base/src/mag/mul.rs` `distance` | `329897ab` |
| `karatsuba` | `engines/slean-base/src/mag/mul.rs` `karatsuba` | `875eeb1c` |
| `karatsuba`, given whether both numbers are one slice | `engines/slean-base/src/mag/mul.rs` `by_halves` | `6dc190a5` |
| `ofLength` | `engines/slean-base/src/mag/mul.rs` `of_length` | `01fc2321` |
| `oneKnownLength`, and `ofLength` where it says so | `engines/slean-base/src/mag/mul.rs` `by_known_length` | `173a2f4c` |
| `ofLength` of a square | `engines/slean-base/src/mag/mul.rs` `square_of_length` | `5ca2fc2b` |
| `oneKnownLength` of a square, and `ofLength` where it says so | `engines/slean-base/src/mag/mul.rs` `square_by_length` | `66a674c4` |
| `ofLength` of a square, from its limit on | `engines/slean-base/src/mag/mul.rs` `square_by_halves` | `b8bd89c2` |
| `pieces`, `byPieces` | `engines/slean-base/src/mag/mul.rs` `by_pieces` | `ad38a7d5` |
| `multiply` | `engines/slean-base/src/mag/mul.rs` `multiply` | `71533794` |
| `inParts`, `toom3From`, `toom4From`, `toom42From`, `toom63From` | `engines/slean-base/src/mag/mul.rs` `in_parts` | `a870402f` |
-/

namespace BigNumbers

/-- `distance`: `|a − b|` in as many limbs as `a`, and whether `a` is below `b`, for a `b` no longer. The order is that of the first two limbs from the
highest ones down that differ, where the limbs of `a` above those of `b` are 0; one difference is taken then, in that order (`x`, `y`), and what it borrows
from the limbs above. -/
def distance (β : Nat) (a b : List Nat) : List Nat × Bool :=
  let low := a.take b.length
  let below := (a.drop b.length).all (· == 0) && cmpDown low.reverse b.reverse == .lt
  let (x, y) := if below then (b, low) else (low, b)
  let s := row (borrowingSub β) false x y
  (s.1 ++ (rowUp (borrowingSub β) s.2 (a.drop b.length)).1, below)

theorem value_of_zeros_above {β : Nat} {a : List Nat} {k : Nat} (h : (a.drop k).all (· == 0) = true) : value β a = value β (a.take k) := by
  have cut := value_take_drop (β := β) a k
  have z : value β (a.drop k) = 0 := by
    have : a.drop k = List.replicate (a.drop k).length 0 := by
      apply List.eq_replicate_iff.2
      refine ⟨rfl, fun x hx => ?_⟩
      have := List.all_eq_true.1 h x hx
      simpa using this
    rw [this, value_zeros]
  rw [cut, z, Nat.mul_zero, Nat.add_zero]

theorem value_pos {β : Nat} (hβ : 0 < β) {xs : List Nat} {x : Nat} (hx : x ∈ xs) (ne : x ≠ 0) : 0 < value β xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [value]
    rcases List.mem_cons.1 hx with e | e
    · subst e; omega
    · have := Nat.mul_le_mul_left β (ih e); omega

/-- A number whose limbs above the `k`-th aren't all 0 is at least `β^k`. -/
theorem le_of_some_above {β : Nat} (hβ : 0 < β) {a : List Nat} {k : Nat} (h : (a.drop k).all (· == 0) = false) : β ^ k ≤ value β a := by
  have cut := value_take_drop (β := β) a k
  obtain ⟨x, hx, ne⟩ : ∃ x ∈ a.drop k, x ≠ 0 := by
    obtain ⟨x, hx, ne⟩ := List.all_eq_false.1 h
    exact ⟨x, hx, by simpa using ne⟩
  have some := value_pos hβ hx ne
  have len : (a.take k).length = k := by
    have : k ≤ a.length := by
      apply Decidable.byContradiction; intro c
      rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
    simp; omega
  rw [cut, len]
  have := Nat.mul_le_mul_left (β ^ k) some
  omega

/-- **`distance` is the absolute value of the difference,** with whether the first number is the smaller one. -/
theorem distance_right {β : Nat} (hβ : 1 < β) {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs β a) (hb : Limbs β b) :
    value β (distance β a b).1 = (if value β a < value β b then value β b - value β a else value β a - value β b)
      ∧ (distance β a b).2 = decide (value β a < value β b)
      ∧ (distance β a b).1.length = a.length ∧ Limbs β (distance β a b).1 := by
  have h0 : 0 < β := by omega
  have lowl : (a.take b.length).length = b.length := by simp; omega
  have order := cmpDown_right (β := β) (xs := (a.take b.length).reverse) (ys := b.reverse) (by simp [lowl])
    (fun x hx => ha.take _ x (by simpa using hx)) (fun x hx => hb x (by simpa using hx))
  rw [List.reverse_reverse, List.reverse_reverse] at order
  simp only [distance]
  cases c : (a.drop b.length).all (· == 0) && cmpDown (a.take b.length).reverse b.reverse == .lt
  case true =>
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨zeros, lt⟩ := c
    rw [order] at lt
    have lt : value β (a.take b.length) < value β b := Nat.compare_eq_lt.1 lt
    have va := value_of_zeros_above (β := β) zeros
    have cut := value_take_drop (β := β) a b.length
    -- the difference is that of the lower limbs, and it borrows nothing from those above
    have nothing (c : Bool) : rowUp (borrowingSub β) c [] = ([], c) := by cases c <;> rfl
    have one : difference β b (a.take b.length) = row (borrowingSub β) false b (a.take b.length) := by
      simp only [difference, lowl, List.take_length, List.drop_length, nothing, List.append_nil]
    obtain ⟨v, n, l⟩ := difference_right hβ (by omega : (a.take b.length).length ≤ b.length) hb (ha.take _)
    have nb : (difference β b (a.take b.length)).2 = false := by
      have := difference_borrow hβ (by omega : (a.take b.length).length ≤ b.length) hb (ha.take _)
      cases e : (difference β b (a.take b.length)).2
      · rfl
      · exact absurd (this.1 e) (by omega)
    rw [nb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
    rw [one] at v n l nb
    have up : rowUp (borrowingSub β) false (a.drop b.length) = (a.drop b.length, false) := by cases a.drop b.length <;> rfl
    simp only [ite_true, nb, up]
    refine ⟨?_, by simp [va, lt], by simp [n]; omega, Limbs.append.2 ⟨l, ha.drop _⟩⟩
    rw [value_append, n]
    rw [lowl] at cut
    simp only [va, lt, ite_true]
    omega
  case false =>
    obtain ⟨v, n, l⟩ := difference_right hβ h ha hb
    have ge : value β b ≤ value β a := by
      cases z : (a.drop b.length).all (· == 0)
      · have := le_of_some_above h0 z
        have := value_lt hb
        omega
      · rw [z, Bool.true_and, beq_eq_false_iff_ne, order] at c
        have va := value_of_zeros_above (β := β) z
        rw [va]
        rcases Nat.lt_or_ge (value β (a.take b.length)) (value β b) with lt | ge
        · exact absurd (Nat.compare_eq_lt.2 lt) c
        · exact ge
    have nb : (difference β a b).2 = false := by
      have := difference_borrow hβ h ha hb
      cases e : (difference β a b).2
      · rfl
      · exact absurd (this.1 e) (by omega)
    rw [nb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
    have nl : ¬ value β a < value β b := by omega
    show value β (difference β a b).1 = _ ∧ false = _ ∧ (difference β a b).1.length = _ ∧ Limbs β (difference β a b).1
    refine ⟨?_, by simp [nl], n, l⟩
    simp only [nl, ite_false]
    omega

/-- What `mul` is asked for: the product of two numbers of up to `n` limbs, the first one no shorter, given whether they are one number (`ptr::eq`). -/
def MultipliesUpTo (β : Nat) (mul : Bool → List Nat → List Nat → List Nat) (n : Nat) : Prop :=
  ∀ s x y, (s = true → x = y) → Limbs β x → Limbs β y → y.length ≤ x.length → x.length ≤ n →
    value β (mul s x y) = value β x * value β y ∧ (mul s x y).length = x.length + y.length ∧ Limbs β (mul s x y)

/-- `karatsuba`: the differences of the halves, their product (`middle`), the products of the low and of the high halves where they go (`r0`, `r2`), the sum
of `r0`'s high half and `r2`'s low half (`s1`) added to `r0`'s low half (`s2`) and to `r2`'s high half (`s3`), the carries, and the middle term. -/
def karatsuba (β : Nat) (mul : Bool → List Nat → List Nat → List Nat) (same : Bool) (a b : List Nat) : List Nat :=
  let h := (a.length + 1) / 2
  let x := distance β (a.take h) (a.drop h)
  let y := distance β (b.take h) (b.drop h)
  let middle := if same then mul true x.1 x.1 else mul false x.1 y.1
  let below := !same && x.2 != y.2
  let r0 := mul same (a.take h) (b.take h)
  let r2 := mul same (a.drop h) (b.drop h)
  let s1 := sum β (r2.take h) (r0.drop h)
  let s2 := sum β s1.1 (r0.take h)
  let s3 := sum β s1.1 (r2.drop h)
  let s4 := sum β s3.1 [s1.2.toNat + s2.2.toNat]
  let h2 := if r2.drop h = [] then [] else (sum β (r2.drop h) [s1.2.toNat + s3.2.toNat + s4.2.toNat]).1
  let r := r0.take h ++ s2.1 ++ s4.1 ++ h2
  r.take h ++ (if below then (sum β (r.drop h) middle).1 else (difference β (r.drop h) middle).1)

/-- Two numbers of `n` limbs that are the same modulo `β^n` are one. -/
theorem eq_of_same_mod {β n x y : Nat} (hx : x < β ^ n) (hy : y < β ^ n) (h : ∃ k : Int, (x : Int) = y + k * (β ^ n : Nat)) : x = y := by
  obtain ⟨k, h⟩ := h
  have hp : (0 : Int) < (β ^ n : Nat) := by omega
  have k1 : k < 1 := by
    apply Decidable.byContradiction; intro c
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ k by omega) (Int.le_of_lt hp)
    omega
  have k2 : -1 < k := by
    apply Decidable.byContradiction; intro c
    have := Int.mul_le_mul_of_nonneg_right (show k ≤ (-1 : Int) by omega) (Int.le_of_lt hp)
    omega
  have : k = 0 := by omega
  subst this; omega

/-- The last step of `karatsuba_right`, where the middle term is added. -/
theorem kara_sum {L0 B vF vR M W c PN e r0 r2 ab D : Int} (pre : L0 + B * vR = r0 + B * (r0 + r2) + B * B * r2 - PN * e)
    (v : vF + W * c = vR + M) (pw : PN = B * W) (kara : ab = r0 + B * (r0 + r2) + B * B * r2 - B * D) (Dm : M = -D) :
    L0 + B * vF = ab + (-e - c) * PN := by
  subst pw Dm kara; grind

/-- The last step of `karatsuba_right`, where the middle term is taken away. -/
theorem kara_difference {L0 B vF vR M W c PN e r0 r2 ab D : Int} (pre : L0 + B * vR = r0 + B * (r0 + r2) + B * B * r2 - PN * e)
    (v : vF + M = vR + W * c) (pw : PN = B * W) (kara : ab = r0 + B * (r0 + r2) + B * B * r2 - B * D) (Dm : -M = -D) :
    L0 + B * vF = ab + (c - e) * PN := by
  have : M = D := by omega
  subst pw this kara; grind

/-- **`karatsuba` is the product,** whatever `mul` is that gives the products of the halves. -/
theorem karatsuba_right {β : Nat} (hβ : 4 ≤ β) {mul : Bool → List Nat → List Nat → List Nat} {same : Bool} {a b : List Nat}
    (hmul : MultipliesUpTo β mul ((a.length + 1) / 2)) (hs : same = true → a = b) (ha : Limbs β a) (hb : Limbs β b)
    (hl : b.length ≤ a.length) (high : (a.length + 1) / 2 < b.length) :
    value β (karatsuba β mul same a b) = value β a * value β b ∧ (karatsuba β mul same a b).length = a.length + b.length
      ∧ Limbs β (karatsuba β mul same a b) := by
  have h1 : 1 < β := by omega
  have h0 : 0 < β := by omega
  generalize hh : (a.length + 1) / 2 = h at *
  have hpos : 1 ≤ h := by omega
  have hn : h ≤ a.length := by omega
  have hn' : a.length - h ≤ h := by omega
  -- (the lengths that the steps below take, while there's little else for `omega` to look at)
  have total : h + h + h + (a.length + b.length - 3 * h) = a.length + b.length := by omega
  have total' : h + (2 * h + (a.length + b.length - 3 * h)) = a.length + b.length := by omega
  have r2h : h ≤ a.length - h + (b.length - h) := by omega
  have h2le : a.length + b.length - 3 * h ≤ h := by omega
  have two : h + h = 2 * h := by omega
  -- the parts
  have la0 : (a.take h).length = h := by simp; omega
  have la1 : (a.drop h).length = a.length - h := by simp
  have lb0 : (b.take h).length = h := by simp; omega
  have lb1 : (b.drop h).length = b.length - h := by simp
  have cuta := value_take_drop (β := β) a h
  have cutb := value_take_drop (β := β) b h
  rw [la0] at cuta
  rw [lb0] at cutb
  -- the differences and the three products
  obtain ⟨xv, xs, xl, xL⟩ := distance_right h1 (by omega) (ha.take h) (ha.drop h)
  obtain ⟨yv, ys, yl, yL⟩ := distance_right h1 (by omega) (hb.take h) (hb.drop h)
  rw [la0] at xl
  rw [lb0] at yl
  obtain ⟨r0v, r0l, r0L⟩ := hmul same (a.take h) (b.take h) (fun e => by rw [hs e]) (ha.take h) (hb.take h) (by omega) (by omega)
  obtain ⟨r2v, r2l, r2L⟩ := hmul same (a.drop h) (b.drop h) (fun e => by rw [hs e]) (ha.drop h) (hb.drop h) (by simp; omega) (by simp; omega)
  have mid : value β (if same then mul true (distance β (a.take h) (a.drop h)).1 (distance β (a.take h) (a.drop h)).1
        else mul false (distance β (a.take h) (a.drop h)).1 (distance β (b.take h) (b.drop h)).1)
        = value β (distance β (a.take h) (a.drop h)).1 * (if same then value β (distance β (a.take h) (a.drop h)).1 else value β (distance β (b.take h) (b.drop h)).1)
      ∧ (if same then mul true (distance β (a.take h) (a.drop h)).1 (distance β (a.take h) (a.drop h)).1
        else mul false (distance β (a.take h) (a.drop h)).1 (distance β (b.take h) (b.drop h)).1).length = 2 * h
      ∧ Limbs β (if same then mul true (distance β (a.take h) (a.drop h)).1 (distance β (a.take h) (a.drop h)).1
        else mul false (distance β (a.take h) (a.drop h)).1 (distance β (b.take h) (b.drop h)).1) := by
    cases same
    · obtain ⟨v, l, L⟩ := hmul false _ _ (by simp) xL yL (by omega) (by omega)
      exact ⟨by simpa using v, by simp [l]; omega, by simpa using L⟩
    · obtain ⟨v, l, L⟩ := hmul true _ _ (fun _ => rfl) xL xL (by omega) (by omega)
      exact ⟨by simpa using v, by simp [l]; omega, by simpa using L⟩
  simp only [karatsuba, hh]
  generalize distance β (a.take h) (a.drop h) = x at *
  generalize distance β (b.take h) (b.drop h) = y at *
  generalize hM : (if same then mul true x.1 x.1 else mul false x.1 y.1) = M at *
  generalize mul same (a.take h) (b.take h) = r0 at *
  generalize mul same (a.drop h) (b.drop h) = r2 at *
  obtain ⟨Mv, Ml, ML⟩ := mid
  rw [la0, lb0] at r0l
  rw [la1, lb1] at r2l
  -- the four halves of the two products
  have l0l : (r0.take h).length = h := by simp; omega
  have h0l : (r0.drop h).length = h := by simp; omega
  have l2l : (r2.take h).length = h := by simp; omega
  have h2l : (r2.drop h).length = a.length + b.length - 3 * h := by simp; omega
  have cut0 := value_take_drop (β := β) r0 h
  have cut2 := value_take_drop (β := β) r2 h
  rw [l0l] at cut0
  rw [l2l] at cut2
  obtain ⟨s1v, s1l, s1L⟩ := sum_right h1 (by omega) (r2L.take h) (r0L.drop h)
  rw [l2l] at s1v s1l
  generalize sum β (r2.take h) (r0.drop h) = s1 at *
  obtain ⟨s2v, s2l, s2L⟩ := sum_right h1 (by omega) s1L (r0L.take h)
  rw [s1l] at s2v s2l
  generalize sum β s1.1 (r0.take h) = s2 at *
  obtain ⟨s3v, s3l, s3L⟩ := sum_right h1 (by omega) s1L (r2L.drop h)
  rw [s1l] at s3v s3l
  generalize sum β s1.1 (r2.drop h) = s3 at *
  have c12 : s1.2.toNat + s2.2.toNat < β := by have := s1.2.toNat_le; have := s2.2.toNat_le; omega
  have one : [s1.2.toNat + s2.2.toNat].length ≤ s3.1.length := by simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨s4v, s4l, s4L⟩ := sum_right h1 one s3L (Limbs.cons.2 ⟨c12, .nil⟩)
  rw [s3l] at s4v s4l
  have v1 : value β [s1.2.toNat + s2.2.toNat] = s1.2.toNat + s2.2.toNat := by simp only [value, Nat.mul_zero, Nat.add_zero]
  rw [v1] at s4v
  generalize sum β s3.1 [s1.2.toNat + s2.2.toNat] = s4 at *
  -- the highest limbs, and what goes above them
  have c134 : s1.2.toNat + s3.2.toNat + s4.2.toNat < β := by
    have := s1.2.toNat_le; have := s3.2.toNat_le; have := s4.2.toNat_le; omega
  obtain ⟨H2, e, H2v, H2l, H2L, H2e⟩ : ∃ H2 : List Nat, ∃ e : Nat,
      value β H2 + β ^ (r2.drop h).length * e = value β (r2.drop h) + (s1.2.toNat + s3.2.toNat + s4.2.toNat)
        ∧ H2.length = (r2.drop h).length ∧ Limbs β H2
        ∧ H2 = (if r2.drop h = [] then [] else (sum β (r2.drop h) [s1.2.toNat + s3.2.toNat + s4.2.toNat]).1) := by
    split
    · rename_i e
      refine ⟨[], s1.2.toNat + s3.2.toNat + s4.2.toNat, ?_, by simp [e], .nil, rfl⟩
      simp [e, value]
    · rename_i e
      have nl : 1 ≤ (r2.drop h).length := by
        cases hd : r2.drop h with
        | nil => exact absurd hd e
        | cons _ _ => simp
      have one : [s1.2.toNat + s3.2.toNat + s4.2.toNat].length ≤ (r2.drop h).length := by
        simp only [List.length_cons, List.length_nil]; omega
      obtain ⟨v, l, L⟩ := sum_right h1 one (r2L.drop h) (Limbs.cons.2 ⟨c134, .nil⟩)
      have v1 : value β [s1.2.toNat + s3.2.toNat + s4.2.toNat] = s1.2.toNat + s3.2.toNat + s4.2.toNat := by
        simp only [value, Nat.mul_zero, Nat.add_zero]
      rw [v1] at v
      exact ⟨_, _, v, l, L, rfl⟩
  rw [← H2e]
  -- the limbs before the middle term
  have rl : (r0.take h ++ s2.1 ++ s4.1 ++ H2).length = a.length + b.length := by
    rw [List.length_append, List.length_append, List.length_append, l0l, s2l, s4l, H2l, h2l]
    exact total
  have rtake : (r0.take h ++ s2.1 ++ s4.1 ++ H2).take h = r0.take h := by
    rw [List.append_assoc, List.append_assoc, List.take_left' l0l]
  have rdrop : (r0.take h ++ s2.1 ++ s4.1 ++ H2).drop h = s2.1 ++ s4.1 ++ H2 := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' l0l, List.append_assoc]
  rw [rtake, rdrop]
  have restl : (s2.1 ++ s4.1 ++ H2).length = 2 * h + (r2.drop h).length := by
    rw [List.length_append, List.length_append, s2l, s4l, H2l, two]
  have restL : Limbs β (s2.1 ++ s4.1 ++ H2) := Limbs.append.2 ⟨Limbs.append.2 ⟨s2L, s4L⟩, H2L⟩
  have restv : value β (s2.1 ++ s4.1 ++ H2) = value β s2.1 + β ^ h * value β s4.1 + β ^ h * β ^ h * value β H2 := by
    rw [value_append, value_append, List.length_append, s2l, s4l, Nat.pow_add]
  -- the whole is below `β^(n+m)`, and so is what's computed: both are one modulo it
  have N : β ^ (a.length + b.length) = β ^ h * (β ^ h * (β ^ h * β ^ (r2.drop h).length)) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have ML' : M.length ≤ (s2.1 ++ s4.1 ++ H2).length := by omega
  have whole : value β a * value β b < β ^ (a.length + b.length) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' (value_lt ha) (value_lt hb)
  -- the product, in integers
  have kara : ((value β a * value β b : Nat) : Int) = value β r0 + β ^ h * (value β r0 + value β r2) + β ^ h * β ^ h * value β r2
      - β ^ h * (((value β (a.take h) : Int) - value β (a.drop h)) * ((value β (b.take h) : Int) - value β (b.drop h))) := by
    rw [r0v, r2v, cuta, cutb]; push_cast; grind
  -- the middle term, with its sign
  have D : (if !same && x.2 != y.2 then (value β M : Int) else - (value β M : Int))
      = - (((value β (a.take h) : Int) - value β (a.drop h)) * ((value β (b.take h) : Int) - value β (b.drop h))) := by
    rw [Mv]
    cases same
    · simp only [Bool.not_false, Bool.true_and]
      rw [xs, ys] at *
      rw [xv, yv]
      by_cases p : value β (a.take h) < value β (a.drop h) <;> by_cases q : value β (b.take h) < value β (b.drop h) <;> simp [p, q] <;> push_cast [Nat.sub_le, p, q] <;> grind
    · obtain rfl := hs rfl
      simp only [Bool.not_true, Bool.false_and, ite_true]
      rw [xv]
      by_cases p : value β (a.take h) < value β (a.drop h) <;> simp [p] <;> grind
  have lt_all : ∀ F : List Nat, F.length = (s2.1 ++ s4.1 ++ H2).length → Limbs β F →
      value β (r0.take h ++ F) < β ^ (a.length + b.length) := by
    intro F fl fL
    have := value_lt (Limbs.append.2 ⟨r0L.take h, fL⟩)
    rwa [List.length_append, fl, l0l, restl, h2l, total'] at this
  -- what's computed is the product modulo `β^(n+m)`
  have v0 := value_take_drop (β := β) r0 h
  rw [l0l] at v0
  have pre : ((value β (r0.take h) + β ^ h * value β (s2.1 ++ s4.1 ++ H2) : Nat) : Int)
      = value β r0 + β ^ h * (value β r0 + value β r2) + β ^ h * β ^ h * value β r2 - (β ^ (a.length + b.length) : Nat) * e := by
    rw [restv, N]
    rw [cut0] at r0v ⊢
    rw [cut2] at r2v ⊢
    push_cast
    have e1 : (value β s1.1 : Int) + (β ^ h : Nat) * s1.2.toNat = value β (r2.take h) + value β (r0.drop h) := by exact_mod_cast s1v
    have e2 : (value β s2.1 : Int) + (β ^ h : Nat) * s2.2.toNat = value β s1.1 + value β (r0.take h) := by exact_mod_cast s2v
    have e3 : (value β s3.1 : Int) + (β ^ h : Nat) * s3.2.toNat = value β s1.1 + value β (r2.drop h) := by exact_mod_cast s3v
    have e4 : (value β s4.1 : Int) + (β ^ h : Nat) * s4.2.toNat = value β s3.1 + (s1.2.toNat + s2.2.toNat) := by exact_mod_cast s4v
    have e5 : (value β H2 : Int) + (β ^ (r2.drop h).length : Nat) * e = value β (r2.drop h) + (s1.2.toNat + s3.2.toNat + s4.2.toNat) := by
      exact_mod_cast H2v
    push_cast at e1 e2 e3 e4 e5
    grind
  have fl : ∀ F : List Nat, F.length = (s2.1 ++ s4.1 ++ H2).length → (r0.take h ++ F).length = a.length + b.length := by
    intro F f
    rw [List.length_append, f, l0l, restl, h2l, total']
  split
  · rename_i below
    obtain ⟨v, l, L⟩ := sum_right h1 ML' restL ML
    refine ⟨?_, fl _ l, Limbs.append.2 ⟨r0L.take h, L⟩⟩
    apply eq_of_same_mod (n := a.length + b.length) (lt_all _ l L) whole
    refine ⟨-(e : Int) - (sum β (s2.1 ++ s4.1 ++ H2) M).2.toNat, ?_⟩
    rw [value_append, l0l]
    have v' : ((value β (sum β (s2.1 ++ s4.1 ++ H2) M).1 : Nat) : Int)
        + (β ^ (s2.1 ++ s4.1 ++ H2).length : Nat) * (sum β (s2.1 ++ s4.1 ++ H2) M).2.toNat = value β (s2.1 ++ s4.1 ++ H2) + value β M := by
      exact_mod_cast v
    have Dm : (value β M : Int) = - (((value β (a.take h) : Int) - value β (a.drop h)) * ((value β (b.take h) : Int) - value β (b.drop h))) := by
      rw [← D]; simp only [below, ite_true]
    rw [restl] at v'
    have pw : (β ^ (a.length + b.length) : Nat) = (β ^ h : Nat) * (β ^ (2 * h + (r2.drop h).length) : Nat) := by
      rw [← Nat.pow_add, h2l, total']
    have pw' : (β : Int) ^ (a.length + b.length) = (β : Int) ^ h * (β : Int) ^ (2 * h + (r2.drop h).length) := by exact_mod_cast pw
    push_cast at v' pre kara ⊢
    exact kara_sum pre v' pw' kara Dm
  · rename_i below
    obtain ⟨v, l, L⟩ := difference_right h1 ML' restL ML
    refine ⟨?_, fl _ l, Limbs.append.2 ⟨r0L.take h, L⟩⟩
    apply eq_of_same_mod (n := a.length + b.length) (lt_all _ l L) whole
    refine ⟨(difference β (s2.1 ++ s4.1 ++ H2) M).2.toNat - (e : Int), ?_⟩
    rw [value_append, l0l]
    have v' : ((value β (difference β (s2.1 ++ s4.1 ++ H2) M).1 : Nat) : Int) + value β M
        = value β (s2.1 ++ s4.1 ++ H2) + (β ^ (s2.1 ++ s4.1 ++ H2).length : Nat) * (difference β (s2.1 ++ s4.1 ++ H2) M).2.toNat := by
      exact_mod_cast v
    have Dm : - (value β M : Int) = - (((value β (a.take h) : Int) - value β (a.drop h)) * ((value β (b.take h) : Int) - value β (b.drop h))) := by
      rw [← D]; simp only [below]; rfl
    rw [restl] at v'
    have pw : (β ^ (a.length + b.length) : Nat) = (β ^ h : Nat) * (β ^ (2 * h + (r2.drop h).length) : Nat) := by
      rw [← Nat.pow_add, h2l, total']
    have pw' : (β : Int) ^ (a.length + b.length) = (β : Int) ^ h * (β : Int) ^ (2 * h + (r2.drop h).length) := by exact_mod_cast pw
    push_cast at v' pre kara ⊢
    exact kara_difference pre v' pw' kara Dm

/-! ## Two numbers of one length that the compiler knows (`of_length`) -/

/-- `of_length`, with `by_known_length` in it: the schoolbook below `halves` limbs, and from there on Karatsuba's, whose three products are of two numbers of
one length again. A square has its own limits, and `square` for the short ones (`square_of_length`, `square_by_halves`): `same` says that both numbers are one,
and `karatsuba` says it of each of the three products. `depth` is the length: each of the three is of a shorter one. -/
def ofLength (w : Nat) (θ : Limits) : (depth : Nat) → (same : Bool) → List Nat → List Nat → List Nat
  | 0, _, a, b => school (2 ^ w) θ.rows a b
  | depth + 1, same, a, b =>
    if same = true ∧ a.length < θ.squareHalves then squarePieces w θ.rows 4 a
    else if same = false ∧ a.length < θ.halves then school (2 ^ w) θ.rows a b
    else karatsuba (2 ^ w) (fun s x y => if oneKnownLength θ s x y = true then ofLength w θ depth s x y else school (2 ^ w) θ.rows x y) same a b

/-- **`of_length` is the product,** of any two numbers of one length, and of one by itself. -/
theorem ofLength_right {w : Nat} (hw : 2 ≤ w) {θ : Limits} (hr : 0 < θ.rows) (hh : 2 ≤ θ.halves) (hq : 2 ≤ θ.squareHalves) (depth : Nat) {same : Bool}
    {a b : List Nat} (hs : same = true → a = b) (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (e : a.length = b.length) :
    value (2 ^ w) (ofLength w θ depth same a b) = value (2 ^ w) a * value (2 ^ w) b ∧ (ofLength w θ depth same a b).length = a.length + b.length
      ∧ Limbs (2 ^ w) (ofLength w θ depth same a b) := by
  have hβ : 4 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this
  have h0 : 0 < 2 ^ w := by omega
  induction depth generalizing same a b with
  | zero => exact school_right hr h0 ha hb
  | succ depth ih =>
    rw [ofLength]
    split
    · rename_i c
      obtain rfl := hs c.1
      obtain ⟨v, l, L⟩ := squarePieces_right (k := 4) (by omega) hr (by omega) ha
      exact ⟨v, by omega, L⟩
    split
    · exact school_right hr h0 ha hb
    · rename_i c d
      have long : 2 ≤ a.length := by cases same <;> simp at c d <;> omega
      refine karatsuba_right hβ (fun s x y hs hx hy hl hn => ?_) hs ha hb (by omega) (by omega)
      split
      · rename_i c; exact ih hs hx hy (oneKnownLength_length c)
      · exact school_right hr h0 hx hy

/-! ## A longer number by pieces, and which way a product takes -/

/-- `by_pieces`' loop: the product of each piece of `m` limbs (the last one may be shorter) with `b`, added where it goes, the `k`-th piece from the limb
`(k + 1)·m` on. -/
def pieces (β : Nat) (mul : Bool → List Nat → List Nat → List Nat) (b : List Nat) : (k : Nat) → (rest r : List Nat) → List Nat
  | k, rest, r =>
    if _h : rest = [] ∨ b.length = 0 then r else
      let piece := rest.take b.length
      let p := if b.length ≤ piece.length then mul false piece b else mul false b piece
      pieces β mul b (k + 1) (rest.drop b.length) (addAt β r ((k + 1) * b.length) p)
termination_by _ rest => rest.length
decreasing_by
  have : 0 < rest.length := List.length_pos_iff.2 (fun h => _h (.inl h))
  have : 0 < b.length := by omega
  simp; omega

/-- `by_pieces`: the first piece's product, zeros above it, and the others' products added. -/
def byPieces (β : Nat) (mul : Bool → List Nat → List Nat → List Nat) (a b : List Nat) : List Nat :=
  pieces β mul b 0 (a.drop b.length) (mul false (a.take b.length) b ++ List.replicate (a.length - b.length) 0)

theorem pieces_right {β : Nat} (hβ : 1 < β) {mul : Bool → List Nat → List Nat → List Nat} {a b : List Nat} (hmul : MultipliesUpTo β mul b.length)
    (ha : Limbs β a) (hb : Limbs β b) (pos : 0 < b.length) (k : Nat) (hk : (k + 1) * b.length ≤ a.length) {r : List Nat} (hr : Limbs β r)
    (rl : r.length = a.length + b.length)
    (rv : ∃ K, value β r + β ^ (a.length + b.length) * K = value β (a.take ((k + 1) * b.length)) * value β b) :
    ∃ K, value β (pieces β mul b k (a.drop ((k + 1) * b.length)) r) + β ^ (a.length + b.length) * K = value β a * value β b
      ∧ (pieces β mul b k (a.drop ((k + 1) * b.length)) r).length = a.length + b.length
      ∧ Limbs β (pieces β mul b k (a.drop ((k + 1) * b.length)) r) := by
  induction h : a.length - (k + 1) * b.length using Nat.strongRecOn generalizing k r with
  | ind d ih =>
    rw [pieces]
    simp only
    split
    · rename_i e
      have e : a.drop ((k + 1) * b.length) = [] := e.resolve_right (by omega)
      have all : a.take ((k + 1) * b.length) = a := List.take_of_length_le (by simpa using e)
      rw [all] at rv
      exact ⟨rv.choose, rv.choose_spec, rl, hr⟩
    · rename_i e
      have some : 0 < (a.drop ((k + 1) * b.length)).length := List.length_pos_iff.2 (fun h => e (.inl h))
      generalize hp : (a.drop ((k + 1) * b.length)).take b.length = piece
      have pl : piece.length = min b.length (a.length - (k + 1) * b.length) := by rw [← hp]; simp
      have pL : Limbs β piece := hp ▸ (ha.drop _).take _
      -- the piece's product
      obtain ⟨pv, pll, pLL⟩ : value β (if b.length ≤ piece.length then mul false piece b else mul false b piece) = value β piece * value β b
          ∧ (if b.length ≤ piece.length then mul false piece b else mul false b piece).length = piece.length + b.length
          ∧ Limbs β (if b.length ≤ piece.length then mul false piece b else mul false b piece) := by
        split
        · exact hmul false piece b (by simp) pL hb (by omega) (by omega)
        · obtain ⟨v, l, L⟩ := hmul false b piece (by simp) hb pL (by omega) (by omega)
          exact ⟨by rw [v, Nat.mul_comm], by rw [l, Nat.add_comm], L⟩
      generalize (if b.length ≤ piece.length then mul false piece b else mul false b piece) = p at *
      obtain ⟨c, av, al, aL⟩ := addAt_right hβ hr pLL (j := (k + 1) * b.length) (by omega) (by rw [pll, pl, rl]; omega)
      have next : (a.drop ((k + 1) * b.length)).drop b.length = a.drop ((k + 1 + 1) * b.length) := by
        rw [List.drop_drop]; congr 1; grind
      rw [next]
      have succ : (k + 1 + 1) * b.length = (k + 1) * b.length + b.length := Nat.succ_mul _ _
      by_cases last : (k + 1 + 1) * b.length ≤ a.length
      · refine ih (a.length - (k + 1 + 1) * b.length) (by grind) (k + 1) last aL (by rw [al, rl]) ?_ rfl
        obtain ⟨K, rv⟩ := rv
        have cut : a.take ((k + 1 + 1) * b.length) = a.take ((k + 1) * b.length) ++ piece := by
          rw [← hp, show (k + 1 + 1) * b.length = (k + 1) * b.length + b.length by grind, List.take_add]
        have tl : (a.take ((k + 1) * b.length)).length = (k + 1) * b.length := by simp; omega
        refine ⟨K + c, ?_⟩
        rw [cut, value_append, tl]
        rw [rl] at av
        generalize β ^ (a.length + b.length) = N at *
        generalize β ^ ((k + 1) * b.length) = A at *
        grind
      · -- the last piece: the rest is empty
        have done : a.drop ((k + 1 + 1) * b.length) = [] := List.drop_eq_nil_of_le (by omega)
        rw [done, pieces]
        simp only [true_or, dite_true]
        obtain ⟨K, rv⟩ := rv
        have cut : a = a.take ((k + 1) * b.length) ++ piece := by
          rw [← hp, List.take_of_length_le (l := a.drop _) (by simp; omega), List.take_append_drop]
        have tl : (a.take ((k + 1) * b.length)).length = (k + 1) * b.length := by simp; omega
        refine ⟨K + c, ?_, by rw [al, rl], aL⟩
        conv => rhs; rw [cut]
        rw [value_append, tl]
        rw [rl] at av
        generalize β ^ (a.length + b.length) = N at *
        generalize β ^ ((k + 1) * b.length) = A at *
        grind

/-- **`by_pieces` is the product,** for an `a` twice as long as `b` or longer. -/
theorem byPieces_right {β : Nat} (hβ : 1 < β) {mul : Bool → List Nat → List Nat → List Nat} {a b : List Nat} (hmul : MultipliesUpTo β mul b.length)
    (ha : Limbs β a) (hb : Limbs β b) (pos : 0 < b.length) (hl : b.length ≤ a.length) :
    value β (byPieces β mul a b) = value β a * value β b ∧ (byPieces β mul a b).length = a.length + b.length ∧ Limbs β (byPieces β mul a b) := by
  have h0 : 0 < β := by omega
  have fl : (a.take b.length).length = b.length := by simp; omega
  obtain ⟨fv, fll, fL⟩ := hmul false (a.take b.length) b (by simp) (ha.take _) hb (by omega) (by omega)
  rw [fl] at fll
  have rl : (mul false (a.take b.length) b ++ List.replicate (a.length - b.length) 0).length = a.length + b.length := by
    simp [fll]; omega
  have rL := Limbs.append.2 ⟨fL, Limbs.zeros h0 (a.length - b.length)⟩
  have one : (0 + 1) * b.length = b.length := by omega
  obtain ⟨K, v, l, L⟩ := pieces_right hβ hmul ha hb pos 0 (by omega) rL rl
    ⟨0, by rw [one, value_append, value_zeros, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero, fv]⟩
  rw [one] at v l L
  simp only [byPieces]
  refine ⟨?_, l, L⟩
  have lt := value_lt L
  rw [l] at lt
  have whole : value β a * value β b < β ^ (a.length + b.length) := by rw [Nat.pow_add]; exact Nat.mul_lt_mul'' (value_lt ha) (value_lt hb)
  generalize β ^ (a.length + b.length) = N at *
  have : K = 0 := by
    apply Decidable.byContradiction; intro c
    have : N * 1 ≤ N * K := Nat.mul_le_mul_left _ (by omega)
    omega
  subst this; omega

/-- A way to multiply in more pieces than two, given the product that it asks for (`mul`), whether both numbers are one, and the numbers. -/
abbrev Way := (Bool → List Nat → List Nat → List Nat) → Bool → List Nat → List Nat → List Nat

/-- What such a way in `k` pieces is asked: the product of numbers of which the shorter one has a top `k`-th, given a `mul` that gives the products of
numbers of up to a `k`-th of the longer one's length and one more. -/
def Gives (β : Nat) (k : Nat) (way : Way) : Prop :=
  ∀ mul same a b, MultipliesUpTo β mul ((a.length + k - 1) / k + 1) → (same = true → a = b) → Limbs β a → Limbs β b → b.length ≤ a.length
    → (k - 1) * ((a.length + k - 1) / k) < b.length →
    value β (way mul same a b) = value β a * value β b ∧ (way mul same a b).length = a.length + b.length ∧ Limbs β (way mul same a b)

/-- What `toom32` is asked: the product of a number of more than two thirds `k` and at most three by one of more than `k` limbs and at most `2k`, given a
`mul` that gives the products of numbers of up to `k + 1` limbs. -/
def Gives32 (β : Nat) (way : Way) : Prop :=
  ∀ mul a b, MultipliesUpTo β mul ((a.length + 2) / 3 + 1) → Limbs β a → Limbs β b → 2 * ((a.length + 2) / 3) < a.length →
    (a.length + 2) / 3 < b.length → b.length ≤ 2 * ((a.length + 2) / 3) →
    value β (way mul false a b) = value β a * value β b ∧ (way mul false a b).length = a.length + b.length ∧ Limbs β (way mul false a b)

/-- What `toom43` is asked: the product of a number of more than three quarters `k` and at most four by one of more than `2k` limbs and at most `3k`,
given a `mul` that gives the products of numbers of up to `k + 1` limbs. -/
def Gives43 (β : Nat) (way : Way) : Prop :=
  ∀ mul a b, MultipliesUpTo β mul ((a.length + 3) / 4 + 1) → Limbs β a → Limbs β b → 3 * ((a.length + 3) / 4) < a.length →
    2 * ((a.length + 3) / 4) < b.length → b.length ≤ 3 * ((a.length + 3) / 4) →
    value β (way mul false a b) = value β a * value β b ∧ (way mul false a b).length = a.length + b.length ∧ Limbs β (way mul false a b)

/-- What `toom53` is asked: the product of a number of more than four fifths `k` and at most five by one of more than `2k` limbs and at most `3k`,
given a `mul` that gives the products of numbers of up to `k + 1` limbs. -/
def Gives53 (β : Nat) (way : Way) : Prop :=
  ∀ mul a b, MultipliesUpTo β mul ((a.length + 4) / 5 + 1) → Limbs β a → Limbs β b → 4 * ((a.length + 4) / 5) < a.length →
    2 * ((a.length + 4) / 5) < b.length → b.length ≤ 3 * ((a.length + 4) / 5) →
    value β (way mul false a b) = value β a * value β b ∧ (way mul false a b).length = a.length + b.length ∧ Limbs β (way mul false a b)

/-- What `toom63` is asked: the product of a number of more than five sixths `k` and at most six by one of more than `2k` limbs and at most `3k`, given
a `mul` that gives the products of numbers of up to `k + 1` limbs. -/
def Gives63 (β : Nat) (way : Way) : Prop :=
  ∀ mul a b, MultipliesUpTo β mul ((a.length + 5) / 6 + 1) → Limbs β a → Limbs β b → 5 * ((a.length + 5) / 6) < a.length →
    2 * ((a.length + 5) / 6) < b.length → b.length ≤ 3 * ((a.length + 5) / 6) →
    value β (way mul false a b) = value β a * value β b ∧ (way mul false a b).length = a.length + b.length ∧ Limbs β (way mul false a b)

/-- What `toom54` is asked: the product of a number of more than four fifths `k` and at most five by one of more than `3k` limbs and at most `4k`,
given a `mul` that gives the products of numbers of up to `k + 1` limbs. -/
def Gives54 (β : Nat) (way : Way) : Prop :=
  ∀ mul a b, MultipliesUpTo β mul ((a.length + 4) / 5 + 1) → Limbs β a → Limbs β b → 4 * ((a.length + 4) / 5) < a.length →
    3 * ((a.length + 4) / 5) < b.length → b.length ≤ 4 * ((a.length + 4) / 5) →
    value β (way mul false a b) = value β a * value β b ∧ (way mul false a b).length = a.length + b.length ∧ Limbs β (way mul false a b)

/-- What `toom42` is asked: the product of a number of more than three quarters `k` and at most four by one of more than one and at most two, given a
`mul` that gives the products of numbers of up to `k + 1` limbs. -/
def Gives42 (β : Nat) (way : Way) : Prop :=
  ∀ mul a b, MultipliesUpTo β mul ((a.length + 3) / 4 + 1) → Limbs β a → Limbs β b → 3 * ((a.length + 3) / 4) < a.length →
    (a.length + 3) / 4 < b.length → b.length ≤ 2 * ((a.length + 3) / 4) →
    value β (way mul false a b) = value β a * value β b ∧ (way mul false a b).length = a.length + b.length ∧ Limbs β (way mul false a b)

/-- From how many limbs of the shorter number on a product takes Toom-3, and a square. -/
def toom3From (θ : Limits) (same : Bool) : Nat := if same then θ.toom3Square else θ.toom3

/-- From how many limbs of the shorter number on a product takes Toom-4, and a square. -/
def toom4From (θ : Limits) (same : Bool) : Nat := if same then θ.toom4Square else θ.toom4

/-- From how many limbs of the shorter number on a number at least twice as long takes Toom-4/2: for a shorter one of 45% of its limbs and more, and for
one of less. -/
def toom42From (θ : Limits) (n m : Nat) : Nat := if 9 * n ≤ 20 * m then θ.toom42 else θ.toom42Longer

/-- From how many limbs of the shorter number on a number at least twice as long takes Toom-6/3: where Toom-4/2 can take it, and where it can't. -/
def toom63From (θ : Limits) (n m : Nat) : Nat := if toom42From θ n m ≤ m ∧ 2 * n ≤ 5 * m then θ.toom63Over42 else θ.toom63

/-- `in_parts`, from Karatsuba's limit on: the way that the length of the shorter number and the shape choose, each asking `mul` for its products. -/
def inParts (w : Nat) (θ : Limits) (toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 : Way) (mul : Bool → List Nat → List Nat → List Nat) (same : Bool)
    (a b : List Nat) : List Nat :=
  if θ.toom54 ≤ b.length ∧ 3 * ((a.length + 4) / 5) < b.length ∧ b.length ≤ 4 * ((a.length + 4) / 5) ∧ 4 * ((a.length + 4) / 5) < a.length
      ∧ (3 * ((a.length + 3) / 4) < b.length ∨ θ.toom54Below ≤ b.length) then toom54 mul false a b
  else if 3 * ((a.length + 3) / 4) < b.length then
    (if b.length < toom3From θ same then karatsuba (2 ^ w) mul same a b
    else if b.length < toom4From θ same then toom3 mul same a b
    else if same = true ∨ b.length < θ.toom6 ∨ b.length ≤ 5 * ((a.length + 5) / 6) then toom4 mul same a b
    else toom6 mul same a b)
  else if b.length ≤ (a.length + 1) / 2 then
    (if toom63From θ a.length b.length ≤ b.length ∧ 2 * ((a.length + 5) / 6) < b.length ∧ 5 * ((a.length + 5) / 6) < a.length
        ∧ (37 * a.length ≤ 100 * b.length ∨ θ.toom63NearAThird ≤ b.length) then toom63 mul false a b
    else if toom42From θ a.length b.length ≤ b.length ∧ 2 * a.length ≤ 5 * b.length then toom42 mul false a b
    else byPieces (2 ^ w) mul a b)
  else if θ.toom53 ≤ b.length ∧ a.length + 14 ≤ 2 * b.length ∧ b.length ≤ 3 * ((a.length + 4) / 5) then toom53 mul false a b
  else if b.length ≤ 2 * ((a.length + 2) / 3) then
    (if θ.toom32 ≤ b.length ∧ a.length + 14 ≤ 2 * b.length then toom32 mul false a b else karatsuba (2 ^ w) mul same a b)
  else (if θ.toom43 ≤ b.length then toom43 mul false a b else karatsuba (2 ^ w) mul same a b)

/-- `multiply`: two numbers of one length that has a function of its own, or a square of one, and a short product by themselves, and longer ones by `inParts`,
which asks `multiply` itself for its products. `fuel` is the longer number's length: each way asks for products of shorter ones. -/
def multiply (w : Nat) (θ : Limits) (toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 : Way) :
    Nat → Bool → List Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | fuel + 1, same, a, b =>
    if oneKnownLength θ same a b = true then ofLength w θ a.length same a b
    else if b.length < θ.karatsuba then school (2 ^ w) θ.rows a b
    else inParts w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54
      (multiply w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 fuel) same a b

/-- **`in_parts` is the product,** whatever the limits are, given ways that are and a `mul` that is for shorter numbers: Toom-3, Toom-4 and Toom-6, and
Toom-4/2, Toom-3/2, Toom-4/3, Toom-5/3, Toom-6/3 and Toom-5/4 for unlike lengths. -/
theorem inParts_right {w : Nat} (hw : 2 ≤ w) {θ : Limits}
    {toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 : Way} (h3 : Gives (2 ^ w) 3 toom3) (h4 : Gives (2 ^ w) 4 toom4)
    (h6 : Gives (2 ^ w) 6 toom6) (h42 : Gives42 (2 ^ w) toom42) (h32 : Gives32 (2 ^ w) toom32) (h43 : Gives43 (2 ^ w) toom43)
    (h53 : Gives53 (2 ^ w) toom53) (h63 : Gives63 (2 ^ w) toom63) (h54 : Gives54 (2 ^ w) toom54) {fuel : Nat}
    {mul : Bool → List Nat → List Nat → List Nat} (hm : MultipliesUpTo (2 ^ w) mul fuel) {same : Bool} {a b : List Nat} (hs : same = true → a = b)
    (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (hl : b.length ≤ a.length) (af : a.length ≤ fuel + 1) (big : 10 ≤ b.length) :
    value (2 ^ w) (inParts w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 mul same a b) = value (2 ^ w) a * value (2 ^ w) b
      ∧ (inParts w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 mul same a b).length = a.length + b.length
      ∧ Limbs (2 ^ w) (inParts w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 mul same a b) := by
  have hβ : 4 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this
  have h1 : 1 < 2 ^ w := by omega
  -- the ways' own products are shorter than the longer number
  have less {n : Nat} (h : n ≤ fuel) : MultipliesUpTo (2 ^ w) mul n := fun s x y e xL yL yl xl => hm s x y e xL yL yl (by omega)
  simp only [inParts]
  split
  · exact h54 _ a b (less (by omega)) ha hb (by omega) (by omega) (by omega)
  rename_i not54
  split
  · rename_i alike
    split
    · exact karatsuba_right hβ (less (by omega)) hs ha hb hl (by omega)
    split
    · exact h3 _ same a b (less (by omega)) hs ha hb hl (by omega)
    split
    · exact h4 _ same a b (less (by omega)) hs ha hb hl (by omega)
    · exact h6 _ same a b (less (by omega)) hs ha hb hl (by omega)
  rename_i unlike
  split
  · rename_i half
    split
    · exact h63 _ a b (less (by omega)) ha hb (by omega) (by omega) (by omega)
    split
    · exact h42 _ a b (less (by omega)) ha hb (by omega) (by omega) (by omega)
    · exact byPieces_right h1 (less (by omega)) ha hb (by omega) (by omega)
  rename_i more
  split
  · exact h53 _ a b (less (by omega)) ha hb (by omega) (by omega) (by omega)
  split
  · rename_i thirds
    split
    · exact h32 _ a b (less (by omega)) ha hb (by omega) (by omega) (by omega)
    · exact karatsuba_right hβ (less (by omega)) hs ha hb hl (by omega)
  · split
    · exact h43 _ a b (less (by omega)) ha hb (by omega) (by omega) (by omega)
    · exact karatsuba_right hβ (less (by omega)) hs ha hb hl (by omega)

/-- **`multiply` is the product,** whatever the limits are but for Karatsuba's, which is 10 limbs or more, given ways that are: Toom-3, Toom-4 and Toom-6,
and Toom-4/2, Toom-3/2, Toom-4/3, Toom-5/3, Toom-6/3 and Toom-5/4 for unlike lengths. -/
theorem multiply_right {w : Nat} (hw : 2 ≤ w) {θ : Limits} (hk : 10 ≤ θ.karatsuba) (hr : 0 < θ.rows) (hh : 2 ≤ θ.halves) (hq : 2 ≤ θ.squareHalves)
    {toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 : Way} (h3 : Gives (2 ^ w) 3 toom3) (h4 : Gives (2 ^ w) 4 toom4)
    (h6 : Gives (2 ^ w) 6 toom6) (h42 : Gives42 (2 ^ w) toom42) (h32 : Gives32 (2 ^ w) toom32) (h43 : Gives43 (2 ^ w) toom43)
    (h53 : Gives53 (2 ^ w) toom53) (h63 : Gives63 (2 ^ w) toom63) (h54 : Gives54 (2 ^ w) toom54) (fuel : Nat) :
    MultipliesUpTo (2 ^ w) (multiply w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 fuel) fuel := by
  have hβ : 4 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this
  have h1 : 1 < 2 ^ w := by omega
  have h0 : 0 < 2 ^ w := by omega
  induction fuel with
  | zero =>
    intro s x y _ _ _ yl xl
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    have : y = [] := List.length_eq_zero_iff.1 (by omega)
    subst_vars
    simp [multiply, value, Limbs.nil]
  | succ fuel ih =>
    intro same a b hs ha hb hl af
    simp only [multiply]
    split
    · rename_i c; exact ofLength_right hw hr hh hq _ hs ha hb (oneKnownLength_length c)
    split
    · exact school_right hr h0 ha hb
    rename_i _ big
    exact inParts_right hw h3 h4 h6 h42 h32 h43 h53 h63 h54 ih hs ha hb hl af (by omega)

/-- **`mul_mag` is the product,** with `multiply` for the longer numbers, given a transform and Toom and Cook's ways that are. -/
theorem mulMag_multiply_right {w : Nat} (hw : 2 ≤ w) {θ : Limits} (hk : 10 ≤ θ.karatsuba) (hr : 0 < θ.rows) (hh : 2 ≤ θ.halves) (hq : 2 ≤ θ.squareHalves)
    {toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 : Way} (h3 : Gives (2 ^ w) 3 toom3) (h4 : Gives (2 ^ w) 4 toom4)
    (h6 : Gives (2 ^ w) 6 toom6) (h42 : Gives42 (2 ^ w) toom42) (h32 : Gives32 (2 ^ w) toom32) (h43 : Gives43 (2 ^ w) toom43)
    (h53 : Gives53 (2 ^ w) toom53) (h63 : Gives63 (2 ^ w) toom63) (h54 : Gives54 (2 ^ w) toom54)
    {takes : List Nat → List Nat → Bool}
    {transform : List Nat → List Nat → List Nat}
    (ht : ∀ a b, Limbs (2 ^ w) a → Limbs (2 ^ w) b → value (2 ^ w) (transform a b) = value (2 ^ w) a * value (2 ^ w) b ∧ Limbs (2 ^ w) (transform a b))
    {same : Bool} {xs ys : List Nat} (hs : same = true → xs = ys) (hx : Limbs (2 ^ w) xs) (hy : Limbs (2 ^ w) ys) :
    let m := mulMag w θ takes transform (fun s a b => ofLength w θ a.length s a b)
      (fun s a b => multiply w θ toom3 toom4 toom6 toom42 toom32 toom43 toom53 toom63 toom54 a.length s a b) same xs ys
    value (2 ^ w) m = value (2 ^ w) xs * value (2 ^ w) ys ∧ Limbs (2 ^ w) m ∧ Normal m :=
  mulMag_right (by omega) hr ht (fun s a b hs ha hb e => by
    obtain ⟨v, _, l⟩ := ofLength_right hw hr hh hq a.length hs ha hb e
    exact ⟨v, l⟩) (fun s a b e ha hb bl => by
    obtain ⟨v, _, l⟩ := multiply_right hw hk hr hh hq h3 h4 h6 h42 h32 h43 h53 h63 h54 a.length s a b e ha hb bl (Nat.le_refl _)
    exact ⟨v, l⟩) hs hx hy

end BigNumbers

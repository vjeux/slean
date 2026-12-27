import BigNumbers.Karatsuba

/-!
# Products of two numbers of one length that the compiler knows

`of_one_length` is what `Nat.powMod` multiplies and squares by for a modulus of up to nine limbs. A square of 6 and 7 limbs goes in rows (`square_rows`):
the products of each four limbs with each other and with all limbs above them, those of each limb above the last four with the limbs above it, and the
last pass that doubles them and adds the limbs' squares. It's the square of a number of any length (`squareRows_right`). The other lengths go by the ways
that every product has, proved in `Products.lean`, and whatever `of_one_length` takes, it gives the product (`ofOneLength_right`).

| here | in the code | as read |
|---|---|---|
| `mulAt`, `ownRows`, `rowsFours`, `onesRows`, `squareRows` | `engines/slean-base/src/mag/mul.rs` `square_rows` | `0db3997d` |
| `ofOneLength` | `engines/slean-base/src/mag/mul.rs` `of_one_length` | `128dbd79` |
-/

namespace BigNumbers

/-! ## A square in rows (`square_rows`) -/

/-- `[r[i + |xs|], …] = add_mul(&mut r[i..i + |xs|], xs, ys)`: `xs·ys` added at limb `i`, and what's above its last limb written in the `|ys|` limbs above
it, where they're 0. -/
def mulAt (β : Nat) (ys r : List Nat) (i : Nat) (xs : List Nat) : List Nat :=
  let s := addMul β ys (List.replicate ys.length 0) ((r.drop i).take xs.length) xs
  r.take i ++ s.1 ++ s.2 ++ r.drop (i + xs.length + ys.length)

theorem value_all_zero {β : Nat} {xs : List Nat} (h : xs.all (· == 0) = true) : value β xs = 0 := by
  have := value_of_zeros_above (β := β) (a := xs) (k := 0) (by simpa using h)
  simpa [value] using this

/-- **`mulAt` adds the product,** where the limbs that it writes are 0. -/
theorem mulAt_right {β : Nat} (hβ : 1 < β) {ys r xs : List Nat} {i : Nat} (hy : ys ≠ []) (Ly : Limbs β ys) (Lr : Limbs β r) (Lx : Limbs β xs)
    (fits : i + xs.length + ys.length ≤ r.length) (zero : ((r.drop (i + xs.length)).take ys.length).all (· == 0) = true) :
    value β (mulAt β ys r i xs) = value β r + β ^ i * (value β xs * value β ys) ∧ (mulAt β ys r i xs).length = r.length
      ∧ Limbs β (mulAt β ys r i xs) := by
  have h0 : 0 < β := by omega
  simp only [mulAt]
  have ml : ((r.drop i).take xs.length).length = xs.length := by simp; omega
  obtain ⟨v, l1, l2, L1, L2⟩ := addMul_right h0 hy Ly (above := List.replicate ys.length 0) (rs := (r.drop i).take xs.length) (as := xs) (by simp) ml
    (Limbs.zeros h0 _) ((Lr.drop i).take _) Lx
  rw [value_zeros, Nat.add_zero, ml] at v
  rw [ml] at l1
  have tl : (r.take i).length = i := by simp; omega
  have cut1 := value_take_drop (β := β) r i
  have cut2 := value_take_drop (β := β) (r.drop i) xs.length
  have cut3 := value_take_drop (β := β) (r.drop (i + xs.length)) ys.length
  simp only [List.drop_drop] at cut2 cut3
  have zl : ((r.drop (i + xs.length)).take ys.length).length = ys.length := by simp; omega
  rw [tl] at cut1
  rw [ml] at cut2
  rw [zl] at cut3
  have z := value_all_zero (β := β) zero
  rw [z, Nat.zero_add] at cut3
  refine ⟨?_, by simp only [List.length_append, tl, l1, l2, List.length_drop]; omega,
    Limbs.append.2 ⟨Limbs.append.2 ⟨Limbs.append.2 ⟨Lr.take i, L1⟩, L2⟩, Lr.drop _⟩⟩
  generalize hs : addMul β ys (List.replicate ys.length 0) ((r.drop i).take xs.length) xs = s at *
  have e1 : value β (r.take i ++ s.1 ++ s.2 ++ r.drop (i + xs.length + ys.length))
      = value β (r.take i) + β ^ i * (value β s.1 + β ^ xs.length * (value β s.2 + β ^ ys.length * value β (r.drop (i + xs.length + ys.length)))) := by
    rw [value_append, value_append, value_append]
    simp only [List.length_append, tl, l1, l2, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [e1, cut1, cut2, cut3]
  generalize value β s.1 = S1 at *
  generalize value β s.2 = S2 at *
  generalize value β ((r.drop i).take xs.length) = M at *
  generalize value β (r.take i) = T at *
  generalize value β xs = X at *
  generalize value β ys = Y at *
  generalize value β (r.drop (i + xs.length + ys.length)) = W at *
  generalize β ^ i = P at *
  generalize β ^ xs.length = Q at *
  generalize β ^ ys.length = R at *
  have e2 : P * (S1 + Q * (S2 + R * W)) = P * (M + X * Y) + P * (Q * (R * W)) := by rw [← v]; simp only [Nat.mul_add]; omega
  rw [e2]
  simp only [Nat.mul_add]
  omega

/-- A number below `β^k` has only zeros from its limb `k` on. -/
theorem zeros_of_lt {β : Nat} (hβ : 0 < β) {r : List Nat} {k : Nat} (h : value β r < β ^ k) : (r.drop k).all (· == 0) = true := by
  rw [List.all_eq_true]
  intro x hx
  apply Decidable.byContradiction
  intro c
  have ne : x ≠ 0 := by simpa using c
  have pos := value_pos hβ hx ne
  have cut := value_take_drop (β := β) r k
  have tl : (r.take k).length = k := by
    have : k ≤ r.length := by
      apply Decidable.byContradiction; intro c'
      have : r.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hx; simp at hx
    simp; omega
  rw [tl] at cut
  have : β ^ k * 1 ≤ β ^ k * value β (r.drop k) := Nat.mul_le_mul_left _ pos
  omega

/-- The products of two different limbs, a limb up, are at most the square. -/
theorem cross_le (β : Nat) (t : List Nat) : β * crossValue β t ≤ value β t * value β t := by
  induction t with
  | nil => simp [crossValue, value]
  | cons y ys ih =>
    simp only [crossValue, value]
    have : β * β * (β * crossValue β ys) ≤ β * β * (value β ys * value β ys) := Nat.mul_le_mul_left _ ih
    generalize value β ys = V at *
    generalize crossValue β ys = C at *
    have e1 : β * (V * y + β ^ 2 * C) = β * V * y + β * β * (β * C) := by rw [Nat.pow_two]; grind
    have e2 : (y + β * V) * (y + β * V) = y * y + 2 * (β * V * y) + β * β * (V * V) := by grind
    rw [e1, e2]
    omega

/-- `square_rows`' products of a four's limbs with each other (`own`): three rows of `add_mul`, each one's highest limb written above it. -/
def ownRows (β : Nat) (x : List Nat) : List Nat :=
  mulAt β [x.getD 2 0] (mulAt β [x.getD 1 0] (mulAt β [x.getD 0 0] (List.replicate 6 0) 0 (x.drop 1)) 2 (x.drop 2)) 4 (x.drop 3)

/-- `square_rows`' fours: the `i`-th four by a row with all limbs above it (at limb `8i + 4`, what's above that row written above it), and its own
products added a limb up (at `8i + 1`). -/
def rowsFours (β : Nat) (a : List Nat) : Nat → List Nat → List Nat
  | 0, r => r
  | i + 1, r =>
    let r := rowsFours β a i r
    let x := (a.drop (4 * i)).take 4
    addAt β (mulAt β x r (8 * i + 4) (a.drop (4 * i + 4))) (8 * i + 1) (ownRows β x)

/-- `square_rows`' rows of the limbs above the last four (from limb `F`): the `i`-th by those above it, at limb `2(F + i) + 1`, its highest limb written
above it. -/
def onesRows (β F : Nat) (a : List Nat) : Nat → List Nat → List Nat
  | 0, r => r
  | i + 1, r => mulAt β [a.getD (F + i) 0] (onesRows β F a i r) (2 * (F + i) + 1) (a.drop (F + i + 1))

/-- `square_rows`: the fours, the rows of the limbs above them, and the last pass. -/
def squareRows (w : Nat) (a : List Nat) : List Nat :=
  let F := 4 * (a.length / 4)
  doubled w a (onesRows (2 ^ w) F a (a.length - F) (rowsFours (2 ^ w) a (a.length / 4) (List.replicate (2 * a.length) 0)))

/-- The products of two different limbs of which the lower one is below limb `P`, by the powers of `β` where they go. -/
def partCross (β : Nat) (a : List Nat) (P : Nat) : Nat :=
  β * crossValue β (a.take P) + β ^ P * value β (a.take P) * value β (a.drop P)

/-- The next `k` limbs' part: their products with the limbs above them, and with each other. -/
theorem partCross_add {β : Nat} (a : List Nat) {P k : Nat} (hP : P + k ≤ a.length) :
    partCross β a (P + k) = partCross β a P + β ^ (2 * P + k) * (value β (a.drop (P + k)) * value β ((a.drop P).take k))
      + β ^ (2 * P + 1) * crossValue β ((a.drop P).take k) := by
  have tl : (a.take P).length = P := by simp; omega
  have xl : ((a.drop P).take k).length = k := by simp; omega
  have d1 := value_take_drop (β := β) (a.drop P) k
  rw [List.drop_drop, xl] at d1
  simp only [partCross]
  rw [List.take_add, d1, value_append, tl]
  generalize (a.drop P).take k = x at *
  generalize value β (a.drop (P + k)) = D
  have p1 : β ^ (P + k) = β ^ P * β ^ k := Nat.pow_add ..
  have p2 : β ^ (2 * P + k) = β ^ P * β ^ P * β ^ k := by rw [show 2 * P + k = P + P + k by omega, Nat.pow_add, Nat.pow_add]
  have p3 : β ^ (2 * P + 1) = β ^ P * β ^ P * β := by rw [show 2 * P + 1 = P + P + 1 by omega, Nat.pow_succ, Nat.pow_add]
  have c : β * crossValue β (a.take P ++ x) = β * crossValue β (a.take P) + β ^ P * value β (a.take P) * value β x + β ^ P * β ^ P * β * crossValue β x := by
    rcases Nat.eq_zero_or_pos P with z | z
    · subst z; simp [crossValue, value]
    · have ne : a.take P ≠ [] := by intro e; rw [e] at tl; simp at tl; omega
      have pp : β ^ P = β * β ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have p4 : β ^ (2 * P) = β ^ P * β ^ P := by rw [show 2 * P = P + P by omega, Nat.pow_add]
      rw [crossValue_append _ _ ne, tl, p4]
      generalize hA : β ^ (P - 1) = A at *
      generalize crossValue β (a.take P) = C
      generalize crossValue β x = E
      generalize value β (a.take P) = T
      generalize value β x = X
      rw [Nat.mul_add, Nat.mul_add, pp]
      have e1 : β * (A * T * X) = β * A * T * X := by simp only [Nat.mul_assoc]
      have e2 : β * (β * A * (β * A) * E) = β * A * (β * A) * β * E := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [e1, e2]
  rw [c, p1, p2, p3]
  generalize β ^ P = Q
  generalize β ^ k = K
  generalize crossValue β (a.take P) = C
  generalize crossValue β x = E
  generalize value β (a.take P) = T
  generalize value β x = X
  grind

/-- The products of two different limbs below limb `P` and above are less than `β^(P + n)`. -/
theorem partCross_lt {β : Nat} (hβ : 0 < β) {a : List Nat} (ha : Limbs β a) {P : Nat} (hP : P ≤ a.length) :
    partCross β a P < β ^ (P + a.length) := by
  simp only [partCross]
  have tl : (a.take P).length = P := by simp; omega
  have cut := value_take_drop (β := β) a P
  rw [tl] at cut
  have le := cross_le β (a.take P)
  have tlt := value_lt (ha.take P)
  rw [tl] at tlt
  have alt := value_lt ha
  -- the products are at most `value (a.take P) · value a`
  have bound : β * crossValue β (a.take P) + β ^ P * value β (a.take P) * value β (a.drop P) ≤ value β (a.take P) * value β a := by
    rw [cut, Nat.mul_add]
    have : β ^ P * value β (a.take P) * value β (a.drop P) = value β (a.take P) * (β ^ P * value β (a.drop P)) := by
      rw [Nat.mul_comm (β ^ P), Nat.mul_assoc]
    omega
  have : value β (a.take P) * value β a < β ^ P * β ^ a.length := by
    rcases Nat.eq_zero_or_pos (value β a) with z | z
    · rw [z, Nat.mul_zero]; exact Nat.mul_pos (Nat.pow_pos hβ) (Nat.pow_pos hβ)
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt alt)) (Nat.mul_lt_mul_of_pos_right tlt (Nat.pow_pos hβ))
  rw [Nat.pow_add]; omega

/-- `mulAt` leaves the limbs above those it writes as they were. -/
theorem mulAt_drop {β : Nat} (hβ : 1 < β) {ys r xs : List Nat} {i : Nat} (hy : ys ≠ []) (Ly : Limbs β ys) (Lr : Limbs β r) (Lx : Limbs β xs)
    (fits : i + xs.length ≤ r.length) :
    (mulAt β ys r i xs).drop (i + xs.length + ys.length) = r.drop (i + xs.length + ys.length) := by
  have h0 : 0 < β := by omega
  have ml : ((r.drop i).take xs.length).length = xs.length := by simp; omega
  obtain ⟨_, l1, l2, _, _⟩ := addMul_right h0 hy Ly (above := List.replicate ys.length 0) (rs := (r.drop i).take xs.length) (as := xs) (by simp) ml
    (Limbs.zeros h0 _) ((Lr.drop i).take _) Lx
  rw [ml] at l1
  have tl : (r.take i).length = i := by simp; omega
  simp only [mulAt]
  exact List.drop_left' (by simp only [List.length_append, tl, l1, l2])

/-- **`own` is the products of a four's limbs with each other,** a limb up. -/
theorem ownRows_right {w : Nat} (hw : 0 < w) {x : List Nat} (hx : Limbs (2 ^ w) x) (l4 : x.length = 4) :
    value (2 ^ w) (ownRows (2 ^ w) x) = crossValue (2 ^ w) x ∧ (ownRows (2 ^ w) x).length = 6 ∧ Limbs (2 ^ w) (ownRows (2 ^ w) x) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  match x, l4 with
  | [x0, x1, x2, x3], _ =>
    have L0 : x0 < 2 ^ w := hx x0 (by simp)
    have L1 : x1 < 2 ^ w := hx x1 (by simp)
    have L2 : x2 < 2 ^ w := hx x2 (by simp)
    have L3 : x3 < 2 ^ w := hx x3 (by simp)
    have Lx123 : Limbs (2 ^ w) [x1, x2, x3] := Limbs.cons.2 ⟨L1, Limbs.cons.2 ⟨L2, Limbs.cons.2 ⟨L3, .nil⟩⟩⟩
    have Lx23 : Limbs (2 ^ w) [x2, x3] := Limbs.cons.2 ⟨L2, Limbs.cons.2 ⟨L3, .nil⟩⟩
    have Lx3 : Limbs (2 ^ w) [x3] := Limbs.cons.2 ⟨L3, .nil⟩
    simp only [ownRows, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    obtain ⟨v1, n1, M1⟩ := mulAt_right h1 (ys := [x0]) (r := List.replicate 6 0) (i := 0) (xs := [x1, x2, x3]) (by simp) (Limbs.cons.2 ⟨L0, .nil⟩)
      (Limbs.zeros h0 6) Lx123 (by simp) (by simp)
    have d1 := mulAt_drop h1 (ys := [x0]) (r := List.replicate 6 0) (i := 0) (xs := [x1, x2, x3]) (by simp) (Limbs.cons.2 ⟨L0, .nil⟩)
      (Limbs.zeros h0 6) Lx123 (by simp)
    simp only [List.length_cons, List.length_nil] at d1
    generalize mulAt (2 ^ w) [x0] (List.replicate 6 0) 0 [x1, x2, x3] = o1 at *
    obtain ⟨v2, n2, M2⟩ := mulAt_right h1 (ys := [x1]) (r := o1) (i := 2) (xs := [x2, x3]) (by simp) (Limbs.cons.2 ⟨L1, .nil⟩) M1 Lx23
      (by simp [n1]) (by simp only [List.length_cons, List.length_nil]; rw [show 2 + (0 + 1 + 1) = 4 by rfl, d1]; decide)
    have d2 := mulAt_drop h1 (ys := [x1]) (r := o1) (i := 2) (xs := [x2, x3]) (by simp) (Limbs.cons.2 ⟨L1, .nil⟩) M1 Lx23 (by simp [n1])
    simp only [List.length_cons, List.length_nil] at d2
    generalize mulAt (2 ^ w) [x1] o1 2 [x2, x3] = o2 at *
    have d15 : o1.drop 5 = [0] := by
      have : o1.drop 5 = (o1.drop 4).drop 1 := by rw [List.drop_drop]
      rw [this, show 0 + 3 + (0 + 1) = 4 by rfl] at *; rw [d1]; decide
    obtain ⟨v3, n3, M3⟩ := mulAt_right h1 (ys := [x2]) (r := o2) (i := 4) (xs := [x3]) (by simp) (Limbs.cons.2 ⟨L2, .nil⟩) M2 Lx3
      (by simp [n2, n1]) (by simp only [List.length_cons, List.length_nil]; rw [show 2 + (0 + 1 + 1) + (0 + 1) = 5 by rfl] at d2; rw [d2, d15]; decide)
    refine ⟨?_, by rw [n3, n2, n1]; simp, M3⟩
    rw [v3, v2, v1, value_zeros]
    simp only [crossValue, value]
    grind

/-- **`square_rows`' fours** add the products of each four with the limbs above it, and with each other. -/
theorem rowsFours_right {w : Nat} (hw : 0 < w) {a : List Nat} (ha : Limbs (2 ^ w) a) (i : Nat) (hi : 4 * i ≤ a.length) :
    let r := rowsFours (2 ^ w) a i (List.replicate (2 * a.length) 0)
    value (2 ^ w) r = partCross (2 ^ w) a (4 * i) ∧ r.length = 2 * a.length ∧ Limbs (2 ^ w) r := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  induction i with
  | zero => exact ⟨by simp [rowsFours, partCross, value_zeros, crossValue, value], by simp [rowsFours], Limbs.zeros h0 _⟩
  | succ i ih =>
    obtain ⟨v, l, L⟩ := ih (by omega)
    simp only [rowsFours]
    generalize rowsFours (2 ^ w) a i (List.replicate (2 * a.length) 0) = R at *
    have xl : ((a.drop (4 * i)).take 4).length = 4 := by simp; omega
    have dl : (a.drop (4 * i + 4)).length = a.length - (4 * i + 4) := by simp
    have bound := partCross_lt h0 ha (P := 4 * i) (by omega)
    rw [← v] at bound
    have zero : ((R.drop (8 * i + 4 + (a.drop (4 * i + 4)).length)).take ((a.drop (4 * i)).take 4).length).all (· == 0) = true := by
      have z := zeros_of_lt h0 bound
      rw [show 8 * i + 4 + (a.drop (4 * i + 4)).length = 4 * i + a.length by rw [dl]; omega]
      rw [List.all_eq_true] at z ⊢
      intro y hy; exact z y (List.mem_of_mem_take hy)
    have step := partCross_add (β := 2 ^ w) a (P := 4 * i) (k := 4) (by omega)
    obtain ⟨ov, ol, oL⟩ := ownRows_right hw ((ha.drop (4 * i)).take 4) xl
    obtain ⟨mv, ml, mL⟩ := mulAt_right h1 (ys := (a.drop (4 * i)).take 4) (r := R) (i := 8 * i + 4) (xs := a.drop (4 * i + 4))
      (by intro e; rw [e] at xl; simp at xl) ((ha.drop _).take _) L (ha.drop _) (by rw [dl, xl, l]; omega) zero
    generalize mulAt (2 ^ w) ((a.drop (4 * i)).take 4) R (8 * i + 4) (a.drop (4 * i + 4)) = M at *
    obtain ⟨c, av, al, aL⟩ := addAt_right (j := 8 * i + 1) h1 mL oL (by rw [ml, l]; omega) (by rw [ml, l, ol]; omega)
    rw [ov, mv, v, ml, l] at av
    rw [show 2 * (4 * i) + 4 = 8 * i + 4 by omega, show 2 * (4 * i) + 1 = 8 * i + 1 by omega, show 4 * i + 4 = 4 * (i + 1) by omega] at step
    rw [show 4 * i + 4 = 4 * (i + 1) by omega] at av
    rw [← step] at av
    have lt := partCross_lt h0 ha (P := 4 * (i + 1)) hi
    have big : (2 ^ w) ^ (4 * (i + 1) + a.length) ≤ (2 ^ w) ^ (2 * a.length) := Nat.pow_le_pow_right h0 (by omega)
    have c0 : c = 0 := by
      apply Decidable.byContradiction; intro cn
      have : (2 ^ w) ^ (2 * a.length) * 1 ≤ (2 ^ w) ^ (2 * a.length) * c := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [c0, Nat.mul_zero, Nat.add_zero] at av
    exact ⟨av, by rw [al, ml, l], aL⟩

/-- **The rows of the limbs above the fours** add the products of each with those above it. -/
theorem onesRows_right {w : Nat} (hw : 0 < w) {a : List Nat} (ha : Limbs (2 ^ w) a) {F : Nat} {r : List Nat} (hr : Limbs (2 ^ w) r)
    (rl : r.length = 2 * a.length) (rv : value (2 ^ w) r = partCross (2 ^ w) a F) (j : Nat) (hj : F + j ≤ a.length) :
    value (2 ^ w) (onesRows (2 ^ w) F a j r) = partCross (2 ^ w) a (F + j) ∧ (onesRows (2 ^ w) F a j r).length = 2 * a.length
      ∧ Limbs (2 ^ w) (onesRows (2 ^ w) F a j r) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  induction j with
  | zero => exact ⟨rv, rl, hr⟩
  | succ j ih =>
    obtain ⟨v, l, L⟩ := ih (by omega)
    simp only [onesRows]
    generalize onesRows (2 ^ w) F a j r = R at *
    have dl : (a.drop (F + j + 1)).length = a.length - (F + j + 1) := by simp
    have bound := partCross_lt h0 ha (P := F + j) (by omega)
    rw [← v] at bound
    have at1 : (a.drop (F + j)).take 1 = [a.getD (F + j) 0] := by
      have lt : F + j < a.length := by omega
      rw [List.drop_eq_getElem_cons lt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      rfl
    have yl : a.getD (F + j) 0 < 2 ^ w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact ha _ (List.getElem_mem _)
    have zero : ((R.drop (2 * (F + j) + 1 + (a.drop (F + j + 1)).length)).take [a.getD (F + j) 0].length).all (· == 0) = true := by
      have z := zeros_of_lt h0 bound
      rw [show 2 * (F + j) + 1 + (a.drop (F + j + 1)).length = F + j + a.length by rw [dl]; omega]
      rw [List.all_eq_true] at z ⊢
      intro y hy; exact z y (List.mem_of_mem_take hy)
    obtain ⟨mv, ml, mL⟩ := mulAt_right h1 (ys := [a.getD (F + j) 0]) (r := R) (i := 2 * (F + j) + 1) (xs := a.drop (F + j + 1)) (by simp)
      (Limbs.cons.2 ⟨yl, .nil⟩) L (ha.drop _) (by rw [dl, l]; simp; omega) zero
    refine ⟨?_, by rw [ml, l], mL⟩
    rw [mv, v, show F + (j + 1) = F + j + 1 by omega, partCross_add a (P := F + j) (k := 1) (by omega), at1]
    simp [value, crossValue]

/-- **`square_rows` is the square,** of a number of any length. -/
theorem squareRows_right {w : Nat} (hw : 0 < w) {a : List Nat} (ha : Limbs (2 ^ w) a) :
    value (2 ^ w) (squareRows w a) = value (2 ^ w) a * value (2 ^ w) a ∧ (squareRows w a).length = 2 * a.length ∧ Limbs (2 ^ w) (squareRows w a) := by
  simp only [squareRows]
  obtain ⟨rv, rl, rL⟩ := rowsFours_right hw ha (a.length / 4) (by omega)
  obtain ⟨tv, tl, tL⟩ := onesRows_right hw ha rL rl rv (a.length - 4 * (a.length / 4)) (by omega)
  rw [show 4 * (a.length / 4) + (a.length - 4 * (a.length / 4)) = a.length by omega] at tv
  have full : partCross (2 ^ w) a a.length = 2 ^ w * crossValue (2 ^ w) a := by
    simp [partCross, List.take_of_length_le (Nat.le_refl _), value]
  rw [full] at tv
  exact doubled_right hw ha tL tl tv

/-! ## The choice (`of_one_length`) -/

/-- `of_one_length`, of two numbers that are one slice or not. (One limb by itself goes by `by_hand`, as `few_squared` has it.) -/
def ofOneLength (w : Nat) (θ : Limits) (same : Bool) (a b : List Nat) : List Nat :=
  if same = true ∧ (a.length = 6 ∨ a.length = 7) then squareRows w a
  else if same = true ∧ 2 ≤ a.length ∧ a.length ≤ 12 then squareHand w a
  else if a.length < 6 then byHand (2 ^ w) b (List.replicate b.length 0) a (List.replicate a.length 0)
  else if same = false ∧ oneKnownLength θ a b = true then ofLength (2 ^ w) θ a.length a b
  else school (2 ^ w) θ.rows a b

/-- **`of_one_length` is the product,** of two numbers of one length. -/
theorem ofOneLength_right {w : Nat} (hw : 2 ≤ w) {θ : Limits} (hr : 0 < θ.rows) (hh : 2 ≤ θ.halves) {same : Bool} {a b : List Nat} (hs : same = true → a = b)
    (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (e : b.length = a.length) (some : 0 < a.length) :
    value (2 ^ w) (ofOneLength w θ same a b) = value (2 ^ w) a * value (2 ^ w) b ∧ (ofOneLength w θ same a b).length = 2 * a.length
      ∧ Limbs (2 ^ w) (ofOneLength w θ same a b) := by
  have h0 : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [ofOneLength]
  split
  · next c => rw [← hs c.1]; exact squareRows_right (by omega) ha
  · split
    · next c => rw [← hs c.1]; exact squareHand_right (by omega) ha some
    · split
      · obtain ⟨v, l, L⟩ := byHand_right (sum := List.replicate b.length 0) (rs := List.replicate a.length 0) hb (by omega) (Limbs.zeros h0 _) (by simp) ha
          (Limbs.zeros h0 _) (by simp)
        rw [value_zeros, value_zeros, Nat.add_zero, Nat.mul_comm] at v
        exact ⟨v, by omega, L⟩
      · split
        · have hβ : 4 ≤ 2 ^ w := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw; simpa using this
          obtain ⟨v, l, L⟩ := ofLength_right hβ hr hh a.length ha hb e.symm
          exact ⟨v, by omega, L⟩
        · obtain ⟨v, l, L⟩ := school_right hr h0 ha hb
          exact ⟨v, by omega, L⟩

end BigNumbers

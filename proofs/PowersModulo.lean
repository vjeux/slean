/-!
# `Nat.powMod`: `b ^ e % m` without a division at each step

`engines/slean-base/src/mag/pow_mod.rs` computes it as GMP does in Lean: it divides at the beginning, and then a product is brought back to the
length of the modulus by two more products (P. Montgomery's way, for an odd modulus), or by cutting it off (for a power of two); an even modulus goes
by its odd part and its power of two; and several digits of the exponent are taken at once. Lean's own definition squares and divides at each digit
(`Nat.powMod_def` says that it is `b ^ e % m`). Here is proved that every way gives that number (`pow_mod_right`), for all `b`, `e` and `m`:

* **`add_mul`, the row of products on which all products and Montgomery's way stand, limb by limb** (`addMul_right`): any number of limbs at once, each
  half of each product and each carry; and that the one sum that isn't looked at for a carry has none. (The products themselves are `proofs/big-numbers`',
  `Products.lean`: `schoolFrom_right` and `squareHand_right`.)
* **Montgomery's way, on limbs** (`reduce_right`): four at a time and then the rest, what goes above a block being put where the block was and added in
  the end; that the result has the modulus' length and is `t/β^n`; and that it's the modulus at most for a `t` of that length, so that the last step has to
  take it off once at most. The code has the sum in `n` limbs and a carry, and takes `m` off where there's a carry, without a look at the borrow: the two
  are one another's.
* **Montgomery's way by halves** (`byHalves_right`): `q`, the lower half of `t`'s lower half times `−1/m`, and the higher half of `q·m` from that product
  modulo `β^w − 1`, for any `w` of `n` to `2n` limbs, as its lower half is known (`by_halves_higher`: what's above `β^n` of it comes back below then,
  and is put back); that it's `t/β^n` modulo `m` too, below `β^n`, and `m` at most for a `t` of `n` limbs.
* **The digits of the exponent** (`power_right`), for any width, whatever numbers are multiplied: an odd power's place is in the table (`in_the_table`).
* **A word** as a modulus (`word_right`), with the product that `div_2by1` is given (`word_fits`); and an even modulus (`even_right`).
* **A power of two**, an even modulus' or by itself (`twos_right`, `twos_alone`): 0 where the twos of `b`'s lowest limb, which divide it (`lowest_twos`), make it that, the same words' way where it's
  one limb (`word 0 b e β`: a square and a product by wrapping), and else what's below `β^n` of each product.
* **An exponent of few digits**, by any modulus (`plain_right`): each product's remainder by a division.

**What's taken as it says it is, and tested:** the longer products (`products_are_the_schoolbooks`: halves of a square, Karatsuba's, Toom's), and the
lower half of a product and a product modulo `β^w − 1` (`Halves`; `proofs/big-numbers` proves them: `mulLow_right`, `wrappedF_right`). Divisions, those
from the lowest limb up among them (`FromBelow`: there it's `fromBelow_right`), and sums, differences and shifts of limbs are proved in `proofs/big-numbers`. That the Rust code is what stands here: by the table below, which
`cargo xtask proof-check` holds against the code, and by `powers_modulo_are_by_definition`, which compares it with squares and divisions, for each kind of
modulus at each length at which another way begins.

What chooses among the ways (`BY_HALVES`, `FEW_DIGITS`, `FEW_ONES`, `width`, the lengths that the compiler knows) can choose as it likes: `Way` has them all.

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `products`, `carries`, `limb`, `addMul` | `engines/slean-base/src/mag/mul.rs` `add_mul` | `e26cccd6` |
| `lowest`, `clear` | `engines/slean-base/src/mag/pow_mod.rs` `Odd::clear` | `7bd47a86` |
| `clears`, `reduce` | `engines/slean-base/src/mag/pow_mod.rs` `Odd::reduce` | `7ad85ee4` |
| `byHalves`, `byHalvesBack`, `byHalvesTurn` | `engines/slean-base/src/mag/pow_mod.rs` `ByHalves::reduce` | `5596dc3c` |
| `Halves.turn`, any of at most `n` | `engines/slean-base/src/mag/pow_mod.rs` `wide` | `06fc5623` |
| `plain` | `engines/slean-base/src/mag/pow_mod.rs` `Twos::reduce` | `57b13230` |
| `plain` | `engines/slean-base/src/mag/pow_mod.rs` `Plain::reduce` | `0394bb6e` |
| `Way.few` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_plain` | `1e13ffae` |
| `Form.mul` | `engines/slean-base/src/mag/pow_mod.rs` `times` | `8e808a7d` |
| `Form.mul` | `engines/slean-base/src/mag/pow_mod.rs` `product` | `6d4ad945` |
| `Form.square` | `engines/slean-base/src/mag/pow_mod.rs` `square` | `58658d24` |
| `scan`, `next` | `engines/slean-base/src/mag/pow_mod.rs` `next` | `16e98371` |
| `Form.power`: the odd powers that its rounds take, or all that `in_the_table` allows | `engines/slean-base/src/mag/pow_mod.rs` `power` | `84f1f369` |
| `Form.odd`, `Form.loop` | `engines/slean-base/src/mag/pow_mod.rs` `power_in` | `31634d09` |
| `w`, any above 0 | `engines/slean-base/src/mag/pow_mod.rs` `width` | `5686f916` |
| `down`, `word` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_word` | `cb718559` |
| `word` with `s` 0 and `m` `β` | `engines/slean-base/src/mag/pow_mod.rs` `words` | `7a51cb5a` |
| `inverse`, `halvesOf`, `reduceBy`, `odd` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_odd` | `c2931853` |
| `odd`: its power, and back | `engines/slean-base/src/mag/pow_mod.rs` `montgomery` | `6c295e06` |
| `even` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_even` | `65b53a5f` |
| `twos_alone` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_two` | `c76d42dd` |
| `twos`, `lowest_twos`; an `e` of two limbs or more is above `64·n` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_twos` | `cbbf5e0b` |
| `Way`; `pow_zero_right` | `engines/slean-base/src/mag/pow_mod.rs` `ways` | `1fa64713` |
| what `Way` gives, for numbers with zeros above too | `engines/slean-base/src/mag/pow_mod.rs` `pow_mod_into` | `d5274554` |
| the same in a list of its own, without zeros above | `engines/slean-base/src/mag/pow_mod.rs` `pow_mod_mag` | `a2f82410` |
-/

namespace PowersModulo

/-! ## A row of products: `add_mul` -/

/-- The number that limbs are, the lowest one first. -/
def value (β : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + β * value β xs

/-- Each is a limb. -/
def Limbs (β : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x < β

theorem value_append {β : Nat} (xs ys : List Nat) : value β (xs ++ ys) = value β xs + β ^ xs.length * value β ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ]; grind

theorem value_lt {β : Nat} {xs : List Nat} (h : Limbs β xs) : value β xs < β ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih fun y hy => h y (by simp [hy])
    simp only [value, List.length_cons, Nat.pow_succ]
    have : β * (value β xs + 1) ≤ β * β ^ xs.length := Nat.mul_le_mul_left _ hs
    grind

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

/-! ## Numbers that are the same modulo one -/

/-- `a` and `b` are the same modulo `m`. -/
def Same (m a b : Nat) : Prop := (m : Int) ∣ (a : Int) - b

namespace Same

theorem refl (m a : Nat) : Same m a a := ⟨0, by grind⟩
theorem symm {m a b : Nat} (h : Same m a b) : Same m b a := by obtain ⟨c, h⟩ := h; exact ⟨-c, by grind⟩
theorem trans {m a b c : Nat} (h : Same m a b) (h' : Same m b c) : Same m a c := by
  obtain ⟨d, h⟩ := h; obtain ⟨d', h'⟩ := h'; exact ⟨d + d', by grind⟩
theorem mul {m a b c d : Nat} (h : Same m a b) (h' : Same m c d) : Same m (a * c) (b * d) := by
  obtain ⟨x, h⟩ := h; obtain ⟨y, h'⟩ := h'; exact ⟨x * c + b * y, by grind⟩
theorem add {m a b c d : Nat} (h : Same m a b) (h' : Same m c d) : Same m (a + c) (b + d) := by
  obtain ⟨x, h⟩ := h; obtain ⟨y, h'⟩ := h'; exact ⟨x + y, by grind⟩
theorem pow {m a b : Nat} (h : Same m a b) (e : Nat) : Same m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact refl m _
  | succ e ih => simpa [Nat.pow_succ] using ih.mul h
theorem of_mod (m a : Nat) : Same m (a % m) a := by
  refine ⟨-((a / m : Nat) : Int), ?_⟩
  have := Nat.div_add_mod a m
  have : (a : Int) = m * (a / m : Nat) + (a % m : Nat) := by exact_mod_cast this.symm
  grind
theorem eq {m a b : Nat} (h : Same m a b) (ha : a < m) (hb : b < m) : a = b := by
  obtain ⟨c, h⟩ := h
  have hm : (0 : Int) < m := by omega
  have h1 : c < 1 := by
    apply Decidable.byContradiction; intro hc
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ c by omega) (Int.le_of_lt hm)
    omega
  have h2 : -1 < c := by
    apply Decidable.byContradiction; intro hc
    have := Int.mul_le_mul_of_nonneg_left (show c ≤ (-1 : Int) by omega) (Int.le_of_lt hm)
    omega
  have : c = 0 := by omega
  subst this; omega
theorem mod_eq {m a b : Nat} (h : Same m a b) (hm : 0 < m) : a % m = b % m :=
  ((of_mod m a).trans (h.trans (of_mod m b).symm)).eq (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
/-- What is the same modulo `m` is so modulo each of its divisors. -/
theorem of_dvd {m k a b : Nat} (h : Same m a b) (d : k ∣ m) : Same k a b :=
  Int.dvd_trans (by exact_mod_cast d) h
/-- One factor that has no divisor with `m` can go. -/
theorem cancel {m c a b : Nat} (h : Same m (c * a) (c * b)) (hc : Nat.Coprime m c) : Same m a b := by
  have h : (m : Int) ∣ c * ((a : Int) - b) := by obtain ⟨d, h⟩ := h; exact ⟨d, by grind⟩
  have h : m ∣ c * ((a : Int) - b).natAbs := by
    have := Int.natAbs_dvd_natAbs.2 h
    simpa [Int.natAbs_mul] using this
  exact Int.ofNat_dvd_left.2 (hc.dvd_of_dvd_mul_left h)
/-- The same modulo two numbers without a common divisor: the same modulo their product. -/
theorem both {m k a b : Nat} (h : Same m a b) (h' : Same k a b) (hc : Nat.Coprime m k) : Same (m * k) a b := by
  have h : m ∣ ((a : Int) - b).natAbs := Int.ofNat_dvd_left.1 h
  have h' : k ∣ ((a : Int) - b).natAbs := Int.ofNat_dvd_left.1 h'
  exact Int.ofNat_dvd_left.2 (hc.mul_dvd_of_dvd_of_dvd h h')

end Same

/-! ## Montgomery's reduction: `Odd::clear`, `Odd::reduce` -/

/-- The `n` lowest limbs of a number. -/
def limbs (β : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % β :: limbs β n (x / β)

theorem limbs_right {β : Nat} (hβ : 0 < β) (n x : Nat) :
    value β (limbs β n x) = x % β ^ n ∧ (limbs β n x).length = n ∧ Limbs β (limbs β n x) := by
  induction n generalizing x with
  | zero => simp [limbs, value, Limbs, Nat.mod_one]
  | succ n ih =>
    obtain ⟨v, l, s⟩ := ih (x / β)
    refine ⟨?_, by simp [limbs, l], ?_⟩
    · simp only [limbs, value, v]
      rw [Nat.pow_succ, Nat.mul_comm (β ^ n) β, Nat.mod_mul]
    · intro y hy
      simp only [limbs, List.mem_cons] at hy
      cases hy with
      | inl hy => exact hy ▸ Nat.mod_lt _ hβ
      | inr hy => exact s y hy

theorem value_take_drop {β : Nat} (xs : List Nat) (n : Nat) :
    value β xs = value β (xs.take n) + β ^ (xs.take n).length * value β (xs.drop n) := by
  rw [← value_append, List.take_append_drop]

theorem Limbs.take {β : Nat} {xs : List Nat} (h : Limbs β xs) (n : Nat) : Limbs β (xs.take n) :=
  fun x hx => h x (List.mem_of_mem_take hx)
theorem Limbs.drop {β : Nat} {xs : List Nat} (h : Limbs β xs) (n : Nat) : Limbs β (xs.drop n) :=
  fun x hx => h x (List.mem_of_mem_drop hx)
theorem Limbs.append {β : Nat} {xs ys : List Nat} (h : Limbs β xs) (h' : Limbs β ys) : Limbs β (xs ++ ys) := by
  intro x hx
  cases List.mem_append.1 hx with
  | inl hx => exact h x hx
  | inr hx => exact h' x hx
theorem Limbs.zeros {β : Nat} (hβ : 0 < β) (n : Nat) : Limbs β (List.replicate n 0) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact hβ
theorem value_zeros {β : Nat} (n : Nat) : value β (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

/-- The loop of `Odd::clear` that makes `q`: `q[j..] += inverse[..W - j]·t[j]`, what goes above left out. After each step the lowest limb stays. -/
def lowest (β : Nat) (inverse : List Nat) : List Nat → List Nat → List Nat
  | [], q => q
  | t :: ts, q =>
    match (addMul β [t] [0] q (inverse.take q.length)).1 with
    | [] => []
    | d :: ds => d :: lowest β inverse ts ds

theorem lowest_right {β : Nat} {inverse : List Nat} (hβ : 0 < β) (is : Limbs β inverse) (ts q : List Nat) (hl : q.length = ts.length)
    (hi : ts.length ≤ inverse.length) (tl : Limbs β ts) (ql : Limbs β q) :
    Same (β ^ ts.length) (value β (lowest β inverse ts q)) (value β q + value β ts * value β inverse)
      ∧ (lowest β inverse ts q).length = ts.length ∧ Limbs β (lowest β inverse ts q) := by
  induction ts generalizing q with
  | nil => simp [List.length_eq_zero_iff.1 (hl.trans rfl), lowest, value, Limbs, Same.refl]
  | cons t ts ih =>
    have hz : Limbs β [0] := by intro x hx; simp at hx; exact hx ▸ hβ
    have ht : Limbs β [t] := by intro x hx; simp at hx; exact hx ▸ tl t (by simp)
    obtain ⟨v, l, _, s, _⟩ := addMul_right (x := [t]) hβ (by simp) ht (above := [0]) (rs := q) (as := inverse.take q.length) rfl
      (by simp only [List.length_cons] at hl hi; simp; omega) hz ql (is.take _)
    generalize hs : addMul β [t] [0] q (inverse.take q.length) = sum at *
    obtain ⟨s1, up⟩ := sum
    simp only [List.length_cons] at hl hi ⊢
    cases s1 with
    | nil => simp only [List.length_nil] at l; omega
    | cons d ds =>
      simp only [List.length_cons] at l
      obtain ⟨w, n, r⟩ := ih ds (by omega) (by omega) (fun y hy => tl y (by simp [hy])) (fun y hy => s y (by simp [hy]))
      simp only [lowest, hs]
      refine ⟨?_, by simp [n], ?_⟩
      · obtain ⟨c, w⟩ := w
        simp only [value, Nat.mul_zero, Nat.add_zero] at v ⊢
        have cut := value_take_drop (β := β) inverse q.length
        rw [show (inverse.take q.length).length = q.length by simp; omega, hl] at cut
        rw [hl] at v
        refine ⟨c + (value β up : Int) * (-1) - t * value β (inverse.drop (ts.length + 1)), ?_⟩
        have v' : ((d : Int) + β * value β ds) + (β ^ (ts.length + 1) : Nat) * value β up
            = value β q + value β (inverse.take (ts.length + 1)) * t := by exact_mod_cast v
        have cut' : (value β inverse : Int) = value β (inverse.take (ts.length + 1))
            + (β ^ (ts.length + 1) : Nat) * value β (inverse.drop (ts.length + 1)) := by exact_mod_cast cut
        rw [Nat.pow_succ] at v' cut' ⊢
        push_cast at v' cut' w ⊢
        grind
      · intro y hy
        simp only [List.mem_cons] at hy
        cases hy with
        | inl hy => exact hy ▸ s d (by simp)
        | inr hy => exact r y hy

/-- `Odd::clear::<W>`: of the limbs that are done, `t[..i]`, and those that are left, `t[i..]`, the ones after it. -/
def clear (β : Nat) (inverse m : List Nat) (W : Nat) (t : List Nat × List Nat) : List Nat × List Nat :=
  let part := t.2.take m.length
  let q := lowest β (inverse.take W) (part.take W) (List.replicate W 0)
  let s := addMul β q (List.replicate W 0) part m
  (t.1 ++ s.2, s.1.drop W ++ t.2.drop m.length)

/-- What's done and what's left, in their places, are the number that was there and a multiple of `m` that's below `β^i·m`. -/
structure Clears (β : Nat) (m : List Nat) (T : Nat) (t : List Nat × List Nat) : Prop where
  sum : ∃ K, K < β ^ t.1.length ∧ β ^ t.1.length * value β t.2 + β ^ m.length * value β t.1 = T + K * value β m
  length : t.1.length + t.2.length = 2 * m.length
  done : Limbs β t.1
  left : Limbs β t.2

theorem clear_right {β : Nat} {inverse m : List Nat} (hβ : 0 < β) (is : Limbs β inverse) (ms : Limbs β m) {T W : Nat}
    (hi : β ^ inverse.length ∣ value β m * value β inverse + 1) (hW : W ≤ inverse.length) (h0 : 0 < W) {t : List Nat × List Nat}
    (hn : t.1.length + W ≤ m.length) (h : Clears β m T t) :
    Clears β m T (clear β inverse m W t) ∧ (clear β inverse m W t).1.length = t.1.length + W := by
  obtain ⟨done, left⟩ := t
  obtain ⟨⟨K, hK, sum⟩, len, dl, ll⟩ := h
  simp only at *
  generalize hpart : left.take m.length = part
  have pl : part.length = m.length := by rw [← hpart]; simp; omega
  have ps : Limbs β part := hpart ▸ ll.take _
  have hw : (part.take W).length = W := by simp; omega
  have iw : (inverse.take W).length = W := by simp; omega
  obtain ⟨qv, ql, qs⟩ := lowest_right (inverse := inverse.take W) hβ (is.take _) (part.take W) (List.replicate W 0) (by simp [hw])
    (by omega) (ps.take _) (Limbs.zeros hβ W)
  simp only [clear, hpart]
  generalize lowest β (inverse.take W) (part.take W) (List.replicate W 0) = q at *
  rw [hw] at ql qv
  have q0 : q ≠ [] := by intro e; rw [e] at ql; simp at ql; omega
  obtain ⟨v, l1, l2, s1, s2⟩ := addMul_right hβ q0 qs (above := List.replicate W 0) (rs := part) (as := m) (by simp [ql]) pl
    (Limbs.zeros hβ W) ps ms
  generalize addMul β q (List.replicate W 0) part m = s at *
  obtain ⟨r, up⟩ := s
  simp only at *
  rw [value_zeros, Nat.add_zero, pl] at v
  have rl : (r.take W).length = W := by simp; omega
  -- the lowest `W` limbs are 0
  have r0 : value β (r.take W) = 0 := by
    have hd : Same (β ^ W) (value β r) 0 := by
      have h1 : Same (β ^ W) (value β r) (value β part + value β m * value β q) := by
        refine ⟨-((β ^ (m.length - W) * value β up : Nat) : Int), ?_⟩
        have e : β ^ m.length = β ^ W * β ^ (m.length - W) := by rw [← Nat.pow_add]; congr 1; omega
        rw [e] at v
        have : (value β r : Int) + ((β ^ W * β ^ (m.length - W) * value β up : Nat) : Int) = ((value β part + value β m * value β q : Nat) : Int) := by exact_mod_cast v
        push_cast at this ⊢
        grind
      have cut := value_take_drop (β := β) part W
      rw [hw] at cut
      have cuti := value_take_drop (β := β) inverse W
      rw [iw] at cuti
      have h2 : Same (β ^ W) (value β part + value β m * value β q)
          (value β (part.take W) + value β m * (value β (part.take W) * value β inverse)) := by
        refine Same.add ⟨value β (part.drop W), by rw [cut]; push_cast; grind⟩ ((Same.refl _ _).mul ?_)
        rw [value_zeros, Nat.zero_add] at qv
        refine qv.trans ((Same.refl _ _).mul ⟨-(value β (inverse.drop W) : Int), by rw [cuti]; push_cast; grind⟩)
      have h3 : Same (β ^ W) (value β (part.take W) + value β m * (value β (part.take W) * value β inverse)) 0 := by
        obtain ⟨c, hc⟩ := Nat.dvd_trans (Nat.pow_dvd_pow β hW) hi
        refine ⟨(value β (part.take W) * c : Nat), ?_⟩
        have : (value β m : Int) * value β inverse + 1 = (β ^ W : Nat) * c := by exact_mod_cast hc
        push_cast at this ⊢
        grind
      exact h1.trans (h2.trans h3)
    have cut := value_take_drop (β := β) r W
    rw [rl] at cut
    have : Same (β ^ W) (value β (r.take W)) 0 :=
      Same.trans ⟨-(value β (r.drop W) : Int), by rw [cut]; push_cast; grind⟩ hd
    exact this.eq (by have := value_lt (s1.take W); rwa [rl] at this) (Nat.pow_pos hβ)
  refine ⟨⟨⟨K + β ^ done.length * value β q, ?_, ?_⟩, ?_, dl.append s2, (s1.drop _).append (ll.drop _)⟩, by simp [l2, ql]⟩
  · have := value_lt qs
    rw [ql] at this
    simp only [List.length_append, l2, ql, Nat.pow_add]
    have := Nat.mul_le_mul_left (β ^ done.length) (Nat.succ_le_of_lt this)
    grind
  · have cut := value_take_drop (β := β) r W
    rw [rl, r0, Nat.zero_add] at cut
    have cutl := value_take_drop (β := β) left m.length
    rw [hpart, pl] at cutl
    have e : β ^ m.length = β ^ W * β ^ (m.length - W) := by rw [← Nat.pow_add]; congr 1; omega
    have dv : (r.drop W).length = m.length - W := by simp; omega
    simp only [List.length_append, l2, ql, value_append, Nat.pow_add, dv]
    rw [cutl] at sum
    rw [cut] at v
    generalize value β (r.drop W) = R at *
    generalize value β (left.drop m.length) = L at *
    generalize β ^ m.length = N at *
    generalize β ^ (m.length - W) = M at *
    generalize β ^ done.length = D at *
    generalize β ^ W = B at *
    subst e
    grind
  · simp only [List.length_append, List.length_drop, l1, l2, ql]
    omega

/-- `Odd::reduce`, on the `2n` limbs `t`: four limbs at a time, then the one, two or three that are left; and the sum of what's done and what's
left, from which `m` goes where it passes `β^n`. -/
def clears (β : Nat) (inverse m : List Nat) (t : List Nat) : List Nat × List Nat :=
  let fours := (List.range (m.length / 4)).foldl (fun t _ => clear β inverse m 4 t) ([], t)
  if m.length % 4 = 0 then fours else clear β inverse m (m.length % 4) fours

def reduce (β : Nat) (inverse m : List Nat) (t : List Nat) : Nat :=
  let s := clears β inverse m t
  let sum := value β s.2 + value β s.1
  if sum < β ^ m.length then sum else sum - value β m

/-- **`Odd::reduce` gives a number of `n` limbs that's `t/β^n` modulo `m`**, whatever the `2n` limbs `t` are; and `m` at most, where `t` has `n` limbs. -/
theorem reduce_right {β : Nat} {inverse m : List Nat} (hβ : 1 < β) (is : Limbs β inverse) (ms : Limbs β m) (il : inverse.length = 4)
    (hi : β ^ inverse.length ∣ value β m * value β inverse + 1) {t : List Nat} (ts : Limbs β t) (tl : t.length = 2 * m.length) :
    reduce β inverse m t < β ^ m.length ∧ Same (value β m) (β ^ m.length * reduce β inverse m t) (value β t)
      ∧ (value β t < β ^ m.length → reduce β inverse m t ≤ value β m) := by
  have h0 : 0 < β := by omega
  have start : Clears β m (value β t) ([], t) := ⟨⟨0, by simp [value]⟩, by simp [tl], by simp [Limbs], ts⟩
  have fours : ∀ k, 4 * k ≤ m.length →
      let s := (List.range k).foldl (fun t _ => clear β inverse m 4 t) ([], t)
      Clears β m (value β t) s ∧ s.1.length = 4 * k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨start, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, l⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at c l ⊢
      generalize (List.range k).foldl (fun t _ => clear β inverse m 4 t) ([], t) = s at *
      have := clear_right h0 is ms hi (W := 4) (by omega) (by omega) (by omega) c
      exact ⟨this.1, by rw [this.2, l]; omega⟩
  have all : Clears β m (value β t) (clears β inverse m t) ∧ (clears β inverse m t).1.length = m.length := by
    obtain ⟨c, l⟩ := fours (m.length / 4) (by omega)
    simp only [clears] at c l ⊢
    generalize (List.range (m.length / 4)).foldl (fun t _ => clear β inverse m 4 t) ([], t) = s at *
    split
    · exact ⟨c, by omega⟩
    · have := clear_right h0 is ms hi (W := m.length % 4) (by omega) (by omega) (by omega) c
      exact ⟨this.1, by rw [this.2, l]; omega⟩
  obtain ⟨⟨⟨K, hK, sum⟩, len, _, _⟩, l⟩ := all
  simp only [reduce]
  generalize clears β inverse m t = s at *
  rw [l] at sum hK
  rw [← Nat.mul_add] at sum
  generalize value β s.2 + value β s.1 = S at *
  have hm : value β m < β ^ m.length := value_lt ms
  have ht : value β t < β ^ m.length * β ^ m.length := by
    have := value_lt ts; rwa [tl, Nat.two_mul, Nat.pow_add] at this
  generalize β ^ m.length = N at *
  generalize value β m = M at *
  generalize value β t = V at *
  have hN : 0 < N := by omega
  have k1 : K * M ≤ (N - 1) * M := Nat.mul_le_mul_right _ (by omega)
  have k2 : (N - 1) * M + M = N * M := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN]
  have lt : S < N + M := by
    apply Nat.lt_of_mul_lt_mul_left (a := N)
    rw [sum, Nat.mul_add]
    by_cases hM : M = 0
    · subst hM; simp; omega
    · omega
  refine ⟨by split <;> omega, ?_, ?_⟩
  · have base : Same M (N * S) V := ⟨K, by rw [sum]; push_cast; grind⟩
    split
    · exact base
    · have hS : M ≤ S := by omega
      refine Same.trans ⟨-(N : Int), ?_⟩ base
      have : ((S - M : Nat) : Int) = S - M := by omega
      push_cast
      rw [this]
      grind
  · intro small
    have : S ≤ M := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := N)
      rw [sum, Nat.mul_succ]
      by_cases hM : M = 0
      · subst hM; simp; omega
      · omega
    split <;> omega

/-! ## Montgomery's way by halves: `ByHalves::reduce` -/

/-- `ByHalves::reduce`'s steps from the product modulo `B·S − 1` on, where `t`'s lower half `lo` isn't 0: `p + lo`, `B` less, both modulo `B·S − 1` (the
code takes away `β^(n mod w)`, which is `B` modulo `B·S − 1`). That's never all ones (`by_halves_steps`). -/
def byHalvesBack (B S p lo : Nat) : Nat :=
  let x := p + lo
  let x := if x < B * S then x else x - (B * S - 1)
  let c := B % (B * S - 1)
  if c ≤ x then x - c else x + (B * S - 1) - c

/-- `ByHalves::reduce`'s higher half of `q·M`: the `w − n` limbs from `β^n` on below the `n − (w − n)` lowest ones. -/
def byHalvesTurn (B S y : Nat) : Nat := y / B + S * (y % (B / S))

/-- `ByHalves::reduce`, for `B = β^n` and `S = β^(w − n)`, `w` being the length of the product modulo `β^w − 1` (`wide`): `q`, the lower half of the
product of `t`'s lower half and `W` (`low`); `p`, the product of `q` and `M` modulo `B·S − 1` (`wrap`); where `t`'s lower half isn't 0, `p + lo − B`
modulo `B·S − 1` (the code takes away `β^(n mod w)`, which is `B` modulo `B·S − 1`), all ones being 0 there too; that's the higher half of `q·M` with its
`w − n` lowest limbs above the others, which `h` puts back; and then `t`'s higher half, that, and one more where `t`'s lower half isn't 0, less `M` from
`B` on. -/
def byHalves (B S M W : Nat) (low wrap : Nat → Nat → Nat) (T : Nat) : Nat :=
  let lo := T % B
  let p := wrap (low lo W) M
  let y := if lo = 0 then p else byHalvesBack B S p lo
  let h := byHalvesTurn B S y
  let r := T / B + h + (if lo = 0 then 0 else 1)
  if r < B then r else r - M

/-- What `t`'s lower half and that of `q·M` are, for `q` the lower half of `t`'s times `W`: a multiple of `B`. -/
theorem by_halves_key {B M W lo : Nat} (hW : B ∣ M * W + 1) : B ∣ lo * W % B * M + lo := by
  obtain ⟨d, hd⟩ := hW
  apply Nat.dvd_of_mod_eq_zero
  have e : (lo * W % B * M + lo) % B = (lo * W * M + lo) % B := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have f : lo * W * M + lo = B * (lo * d) := by
    have : lo * W * M + lo = lo * (M * W + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm M W, Nat.mul_assoc]
    rw [this, hd]; grind
  rw [e, f, Nat.mul_mod_right]

/-- Two numbers below `B` whose sum is a multiple of it: 0 where the second is, and else `B`. -/
theorem by_halves_sum {B L lo : Nat} (hL : L < B) (hlo : lo < B) (h : B ∣ L + lo) : L + lo = if lo = 0 then 0 else B := by
  obtain ⟨c, hc⟩ := h
  have c2 : c < 2 := by
    apply Decidable.byContradiction; intro g
    have := Nat.mul_le_mul_left B (show 2 ≤ c by omega); omega
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · split <;> omega
  · split <;> omega

/-- `B·H` modulo `B·S − 1`, for an `S` that divides `B`, a multiple of `B` below `B·S − 1` and `H/S`: what `ByHalves::reduce` turns back to `H`. -/
theorem by_halves_turn {B S H y : Nat} (hS : 0 < S) (hSB : S ∣ B) (hH : H + 2 ≤ B) (hy : y < B * S - 1) (same : Same (B * S - 1) y (B * H)) :
    byHalvesTurn B S y = H := by
  unfold byHalvesTurn
  obtain ⟨k, hk⟩ := hSB
  have hB0 : 0 < B := by omega
  have BS : B ≤ B * S := Nat.le_mul_of_pos_right B hS
  -- `B·H` is `B·(H mod S) + H / S` modulo `B·S − 1`, as `B·S` is 1 there, and that's below `B·S − 1`
  have eH := (Nat.mod_add_div H S).symm
  have r1 : H % S < S := Nat.mod_lt H hS
  have qk : H / S < k := Nat.div_lt_of_lt_mul (by rw [← hk]; omega)
  have qB : H / S < B := Nat.lt_of_le_of_lt (Nat.div_le_self H S) (by omega)
  have m1 : ((B * S - 1 : Nat) : Int) = ((B * S : Nat) : Int) - 1 := by omega
  have one : Same (B * S - 1) (B * S) 1 := ⟨1, by rw [m1]; omega⟩
  have t : Same (B * S - 1) (B * H) (B * (H % S) + H / S) := by
    have : B * H = B * (H % S) + B * S * (H / S) := by
      rw [Nat.mul_assoc, ← Nat.mul_add, ← eH]
    rw [this]
    exact (Same.refl _ _).add (by simpa using one.mul (Same.refl _ (H / S)))
  have small : B * (H % S) + H / S < B * S - 1 := by
    have h1 : B * (H % S) ≤ B * (S - 1) := Nat.mul_le_mul_left B (by omega)
    have h2 : B * (S - 1) = B * S - B := by rw [Nat.mul_sub, Nat.mul_one]
    have h3 : H / S ≤ H := Nat.div_le_self H S
    omega
  have ey := (same.trans t).eq hy small
  subst ey
  -- the lowest limbs below `B / S`, the higher ones above
  have hB : B / S = k := by rw [hk]; exact Nat.mul_div_cancel_left k hS
  rw [hB]
  have d1 : (B * (H % S) + H / S) / B = H % S := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hB0, Nat.div_eq_of_lt qB, Nat.zero_add]
  have d2 : (B * (H % S) + H / S) % k = H / S := by
    have : B * (H % S) = k * (S * (H % S)) := by rw [hk, Nat.mul_comm S k, Nat.mul_assoc]
    rw [this, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt qk]
  rw [d1, d2]
  exact Nat.mod_add_div H S

/-- The steps of `ByHalves::reduce` between the product modulo `B·S − 1` and the turn: `p + lo − B` modulo `B·S − 1`, below it. -/
theorem by_halves_steps {B S p lo : Nat} (hB : 3 ≤ B) (hS : 0 < S) (hlo : lo < B) (hp : p < B * S - 1) :
    byHalvesBack B S p lo < B * S - 1 ∧ Same (B * S - 1) (byHalvesBack B S p lo + B) (p + lo) := by
  unfold byHalvesBack
  dsimp only
  generalize ex : p + lo = x
  generalize ex' : (if x < B * S then x else x - (B * S - 1)) = x'
  generalize ec : B % (B * S - 1) = c
  generalize ex'' : (if c ≤ x' then x' - c else x' + (B * S - 1) - c) = x''
  have BS : B ≤ B * S := Nat.le_mul_of_pos_right B hS
  have m0 : 0 < B * S - 1 := by omega
  have cl : c < B * S - 1 := ec ▸ Nat.mod_lt _ m0
  have cB : Same (B * S - 1) c B := ec ▸ Same.of_mod _ _
  -- `B` is 1 modulo `B − 1`, and itself modulo `B·S − 1` for an `S` of 2 or more: not 0
  have c1 : 1 ≤ c := by
    subst ec
    rcases Nat.lt_or_ge S 2 with h | h
    · obtain rfl : S = 1 := by omega
      rw [Nat.mul_one, Nat.mod_eq_sub_mod (by omega : B - 1 ≤ B), show B - (B - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      exact Nat.le_refl 1
    · have : B * 2 ≤ B * S := Nat.mul_le_mul_left B h
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have m1 : ((B * S - 1 : Nat) : Int) = ((B * S : Nat) : Int) - 1 := by omega
  -- `x'` is `p + lo` modulo `B·S − 1`, and no more than `B·S − 1`
  have s1 : Same (B * S - 1) x' x ∧ x' ≤ B * S - 1 := by
    subst ex'
    split
    · exact ⟨Same.refl _ _, by omega⟩
    · refine ⟨⟨-1, ?_⟩, by omega⟩
      have : ((x - (B * S - 1) : Nat) : Int) = (x : Int) - ((B * S - 1 : Nat) : Int) := by omega
      rw [this]; omega
  -- `x''` and `c` together are `x'`, the same with `B`
  have s2 : Same (B * S - 1) (x'' + c) x' ∧ x'' ≤ B * S - 1 := by
    subst ex''
    split
    · exact ⟨⟨0, by omega⟩, by omega⟩
    · refine ⟨⟨1, ?_⟩, by omega⟩
      have : ((x' + (B * S - 1) - c : Nat) : Int) = (x' : Int) + ((B * S - 1 : Nat) : Int) - c := by omega
      push_cast; rw [this]; omega
  -- never all ones: `c` is taken away from no more than all ones, or what's left of `x'` below `c` comes back below all ones
  have s3 : x'' < B * S - 1 := by
    subst ex''
    split <;> omega
  exact ⟨s3, (((Same.refl _ x'').add cB.symm).trans s2.1).trans s1.1⟩

/-- **The higher half of `q·M`,** from its product modulo `B·S − 1` and its lower half `L`, as `ByHalves::reduce` finds it. -/
theorem by_halves_higher {B S L H lo : Nat} (hB : 3 ≤ B) (hS : 0 < S) (hSB : S ∣ B) (hH : H + 2 ≤ B) (hlo : lo < B)
    (sum : L + lo = if lo = 0 then 0 else B) :
    byHalvesTurn B S (if lo = 0 then (L + B * H) % (B * S - 1) else byHalvesBack B S ((L + B * H) % (B * S - 1)) lo) = H := by
  have BS : B ≤ B * S := Nat.le_mul_of_pos_right B hS
  have m0 : 0 < B * S - 1 := by omega
  have pl := Nat.mod_lt (L + B * H) m0
  have pX := Same.of_mod (B * S - 1) (L + B * H)
  split
  · rename_i z
    subst z
    have : L = 0 := by simp at sum; omega
    subst this
    exact by_halves_turn hS hSB hH pl (by simpa using pX)
  · rename_i z
    simp only [z, ite_false] at sum
    obtain ⟨lt, st⟩ := by_halves_steps (p := (L + B * H) % (B * S - 1)) hB hS hlo pl
    refine by_halves_turn hS hSB hH lt ?_
    -- `y + B` is `L + B·H + lo`, which is `B·H + B`
    have : Same (B * S - 1) (byHalvesBack B S ((L + B * H) % (B * S - 1)) lo + B) (B * H + B) := by
      refine st.trans ((pX.add (Same.refl _ lo)).trans ?_)
      have : L + B * H + lo = B * H + (L + lo) := by omega
      rw [this, sum]; exact Same.refl _ _
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by push_cast at hc ⊢; omega⟩

/-- **`ByHalves::reduce` gives a number below `B` that's `T/B` modulo `M`,** and `M` at most where `T` is below `B`, given the lower half of a product
(`low`) and a product modulo `B − 1` (`wrap`), and a `W` that's `−1/M` modulo `B`. -/
theorem byHalves_right {B S M W : Nat} {low wrap : Nat → Nat → Nat} (hB : 3 ≤ B) (hS : 0 < S) (hSB : S ∣ B) (hM0 : 0 < M) (hM : M < B)
    (hW : B ∣ M * W + 1) (hl : ∀ x y, low x y = x * y % B) (hw : ∀ x y, wrap x y = x * y % (B * S - 1)) {T : Nat} (hT : T < B * B) :
    byHalves B S M W low wrap T < B ∧ Same M (B * byHalves B S M W low wrap T) T ∧ (T < B → byHalves B S M W low wrap T ≤ M) := by
  have hB0 : 0 < B := by omega
  simp only [byHalves, hl, hw]
  have eT := (Nat.mod_add_div T B).symm
  have lolt := Nat.mod_lt T hB0
  have hilt : T / B < B := Nat.div_lt_of_lt_mul hT
  have key := by_halves_key (lo := T % B) hW
  generalize T % B = lo at *
  generalize T / B = hi at *
  subst eT
  have qlt := Nat.mod_lt (lo * W) hB0
  generalize lo * W % B = q at *
  have eQ := (Nat.mod_add_div (q * M) B).symm
  have Llt := Nat.mod_lt (q * M) hB0
  have Hlt : q * M / B < M := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right qlt hM0)
  rw [eQ] at key
  generalize q * M % B = L at *
  generalize q * M / B = H at *
  have sum := by_halves_sum Llt lolt (by
    obtain ⟨c, hc⟩ := key
    exact ⟨c - H, by rw [Nat.mul_sub]; omega⟩)
  rw [eQ, by_halves_higher hB hS hSB (by omega) lolt sum]
  -- `B·r` is `T + q·M`
  have br : B * (hi + H + (if lo = 0 then 0 else 1)) = lo + B * hi + q * M := by
    rw [eQ]
    split
    · simp only [*, ite_true] at sum
      rename_i z; subst z; grind
    · rename_i z; simp only [z, ite_false] at sum; grind
  have same : Same M (B * (hi + H + (if lo = 0 then 0 else 1))) (lo + B * hi) := by
    rw [br]; exact ⟨q, by push_cast; grind⟩
  have rle : hi + H + (if lo = 0 then 0 else 1) ≤ B + M - 1 := by split <;> omega
  have rM : hi = 0 → hi + H + (if lo = 0 then 0 else 1) ≤ M := by intro h; subst h; split <;> omega
  generalize hi + H + (if lo = 0 then 0 else 1) = r at *
  refine ⟨by split <;> omega, ?_, ?_⟩
  · split
    · exact same
    · refine Same.trans ⟨-(B : Int), ?_⟩ same
      have : ((r - M : Nat) : Int) = r - M := by omega
      push_cast; rw [this]; grind
  · intro small
    have : hi = 0 := by
      apply Decidable.byContradiction; intro g
      have := Nat.le_mul_of_pos_right B (Nat.pos_of_ne_zero g); omega
    have := rM this
    split <;> omega

/-! ## The exponent, several digits at once: `power` -/

/-- Numbers in a form in which they can be multiplied (`Modulo`): `mul` is a product and its `reduce`, and `Is r y` that `r` stands for `y`. -/
structure Form where
  mul : Nat → Nat → Nat
  Is : Nat → Nat → Prop
  mul_is : ∀ {r s x y : Nat}, Is r x → Is s y → Is (mul r s) (x * y)

namespace Form

variable (F : Form)

/-- `square`. -/
def square (r : Nat) : Nat → Nat
  | 0 => r
  | n + 1 => square (F.mul r r) n

/-- `odd[k]`, each by a product of the one before. -/
def odd (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => F.mul (odd x k) (F.square x 1)

variable {F}

theorem square_is {r x : Nat} (h : F.Is r x) (n : Nat) : F.Is (F.square r n) (x ^ 2 ^ n) := by
  induction n generalizing r x with
  | zero => simpa [square] using h
  | succ n ih =>
    have := ih (F.mul_is h h)
    rwa [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ'] at this

theorem odd_is {x y : Nat} (h : F.Is x y) (k : Nat) : F.Is (F.odd x k) (y ^ (2 * k + 1)) := by
  induction k with
  | zero => simpa [odd] using h
  | succ k ih =>
    have := F.mul_is ih (square_is h 1)
    rwa [← Nat.pow_add] at this

end Form

/-- `bit_length`. -/
def bits (e : Nat) : Nat := if e = 0 then 0 else e.log2 + 1

/-- The loop over the `j` digits of `e` below its `i`-th: what they are; and how many go to the last 1 among them, and what those are (one digit, a 0,
where there's no 1). -/
def scan (e i : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 1, 0)
  | j + 1 =>
    let s := scan e i j
    let digits := 2 * s.1 + e / 2 ^ (i - (j + 1)) % 2
    if digits % 2 = 1 then (digits, j + 1, digits) else (digits, s.2)

/-- How many digits a round takes, and what they are: a 0 alone, or up to `w` from a 1 on. -/
def next (w e i : Nat) : Nat × Nat := (scan e i (if e / 2 ^ (i - 1) % 2 = 1 then min w i else 1)).2

theorem scan_right {e i j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ i) (h : j = 1 ∨ e / 2 ^ (i - 1) % 2 = 1) :
    (scan e i j).1 = e / 2 ^ (i - j) % 2 ^ j ∧ 1 ≤ (scan e i j).2.1 ∧ (scan e i j).2.1 ≤ j
      ∧ (scan e i j).2.2 = e / 2 ^ (i - (scan e i j).2.1) % 2 ^ (scan e i j).2.1
      ∧ ((scan e i j).2.2 = 0 ∨ (scan e i j).2.2 % 2 = 1) ∧ (e / 2 ^ (i - 1) % 2 = 1 → (scan e i j).2.2 % 2 = 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have shorter : e / 2 ^ (i - (j + 1)) % 2 ^ (j + 1) = 2 * (e / 2 ^ (i - j) % 2 ^ j) + e / 2 ^ (i - (j + 1)) % 2 := by
      have : i - j = i - (j + 1) + 1 := by omega
      rw [this, Nat.pow_succ 2 (i - (j + 1)), ← Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mod_mul]
      omega
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.zero_add, Nat.pow_one] at shorter ⊢
      simp only [scan, Nat.mul_zero, Nat.zero_add]
      split <;> rename_i hd <;> simp [hd] <;> omega
    · obtain ⟨d, t1, t2, k, o, o'⟩ := ih (by omega) (by omega) (by omega)
      simp only [scan]
      generalize scan e i j = s at *
      rw [d, ← shorter]
      split
      · rename_i hd
        exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _), Nat.le_refl _, rfl, .inr hd, fun _ => hd⟩
      · exact ⟨rfl, t1, Nat.le_succ_of_le t2, k, o, o'⟩

/-- `power`'s loop: from the digits above the `i`-th on, `r` being the power by those (none before the first). Each round makes `i` less, so `fuel` rounds are
enough where `i` is at most that. -/
def Form.loop (F : Form) (w x e : Nat) : Nat → Nat → Option Nat → Option Nat
  | 0, _, r => r
  | fuel + 1, i, r =>
    if i = 0 then r else
    let taken := next w e i
    let factor := F.odd x (taken.2 / 2)
    F.loop w x e fuel (i - taken.1) <| some <|
      match r with
      | none => factor
      | some r => if 0 < taken.2 then F.mul (F.square r taken.1) factor else F.square r taken.1

/-- `power`. -/
def Form.power (F : Form) (w x e : Nat) : Nat := (F.loop w x e (bits e) (bits e) none).getD 0

/-- What `r` is before the digits below the `i`-th: `y` to the digits above, or none of them has a 1, and the next is one. -/
def Stands (F : Form) (y e i : Nat) : Option Nat → Prop
  | none => e / 2 ^ i = 0 ∧ 0 < i ∧ e / 2 ^ (i - 1) % 2 = 1
  | some r => F.Is r (y ^ (e / 2 ^ i))

theorem loop_right {F : Form} {w x y e : Nat} (hx : F.Is x y) (hw : 1 ≤ w) (fuel i : Nat) (r : Option Nat) (hi : i ≤ fuel)
    (h : Stands F y e i r) : ∃ s, F.loop w x e fuel i r = some s ∧ F.Is s (y ^ e) := by
  induction fuel generalizing i r with
  | zero =>
    have : i = 0 := by omega
    subst this
    cases r with
    | none => simp [Stands] at h
    | some r => exact ⟨r, rfl, by simpa [Stands] using h⟩
  | succ fuel ih =>
    by_cases h0 : i = 0
    · subst h0
      cases r with
      | none => simp [Stands] at h
      | some r => exact ⟨r, by simp [Form.loop], by simpa [Stands] using h⟩
    · have hn : 1 ≤ (next w e i).1 ∧ (next w e i).1 ≤ i ∧ (next w e i).2 = e / 2 ^ (i - (next w e i).1) % 2 ^ (next w e i).1
          ∧ ((next w e i).2 = 0 ∨ (next w e i).2 % 2 = 1) ∧ (e / 2 ^ (i - 1) % 2 = 1 → (next w e i).2 % 2 = 1) := by
        by_cases ht : e / 2 ^ (i - 1) % 2 = 1
        · obtain ⟨_, a, b, c, d, f⟩ := scan_right (e := e) (i := i) (j := min w i) (by omega) (by omega) (.inr ht)
          simp only [next, ht, ite_true]
          exact ⟨a, by omega, c, d, fun _ => f ht⟩
        · obtain ⟨_, a, b, c, d, f⟩ := scan_right (e := e) (i := i) (j := 1) (by omega) (by omega) (.inl rfl)
          simp only [next, ht, ite_false]
          exact ⟨a, by omega, c, d, fun h => absurd h (by simp)⟩
      simp only [Form.loop, h0, ite_false]
      generalize next w e i = taken at *
      obtain ⟨n, k⟩ := taken
      obtain ⟨n1, n2, hk, odd, top⟩ := hn
      simp only at *
      -- the digits above are now those of before, and `k`
      have digits : e / 2 ^ (i - n) = e / 2 ^ i * 2 ^ n + k := by
        have h1 := Nat.div_add_mod (e / 2 ^ (i - n)) (2 ^ n)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.sub_add_cancel n2, ← hk] at h1
        rw [← h1, Nat.mul_comm]
      have factor (hk : k % 2 = 1) : F.Is (F.odd x (k / 2)) (y ^ k) := by
        have := Form.odd_is hx (k / 2)
        rwa [show 2 * (k / 2) + 1 = k by omega] at this
      refine ih _ _ (by omega) ?_
      cases r with
      | none =>
        obtain ⟨z, _, ht⟩ := h
        simp only [Stands, digits, z, Nat.zero_mul, Nat.zero_add]
        exact factor (top ht)
      | some r =>
        simp only [Stands, digits] at h ⊢
        have sq := Form.square_is h n
        rw [← Nat.pow_mul] at sq
        split
        · rw [Nat.pow_add]
          exact F.mul_is sq (factor (by omega))
        · rwa [show k = 0 by omega, Nat.add_zero]

/-- `power`'s table of odd powers has `2^(w-1)`: the one that a round takes is among them. -/
theorem in_the_table {w e i : Nat} (hw : 1 ≤ w) (hi : 0 < i) : (next w e i).2 / 2 < 2 ^ (w - 1) := by
  have : (next w e i).2 < 2 ^ w := by
    simp only [next]
    split
    · rename_i ht
      obtain ⟨_, _, b, c, _⟩ := scan_right (e := e) (i := i) (j := min w i) (by omega) (by omega) (.inr ht)
      rw [c]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
    · obtain ⟨_, _, b, c, _⟩ := scan_right (e := e) (i := i) (j := 1) (by omega) (by omega) (.inl rfl)
      rw [c]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.pow_succ] at this
  simp only [Nat.add_sub_cancel]
  omega

theorem bits_top {e : Nat} (he : 0 < e) : e / 2 ^ bits e = 0 ∧ 0 < bits e ∧ e / 2 ^ (bits e - 1) % 2 = 1 := by
  have h0 : e ≠ 0 := by omega
  simp only [bits, h0, ite_false, Nat.add_sub_cancel]
  have h1 := Nat.lt_log2_self (n := e)
  have h2 := Nat.log2_self_le h0
  refine ⟨Nat.div_eq_of_lt h1, by omega, ?_⟩
  have : e / 2 ^ e.log2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h2
    · rw [Nat.pow_succ] at h1; omega
  rw [this]

/-- **`power` gives what stands for `y^e`,** if `x` stands for `y`: whatever `e` above 0 and whatever width. -/
theorem power_right {F : Form} {w x y e : Nat} (hx : F.Is x y) (hw : 1 ≤ w) (he : 0 < e) : F.Is (F.power w x e) (y ^ e) := by
  obtain ⟨s, h, hs⟩ := loop_right hx hw (bits e) (bits e) none (Nat.le_refl _) (bits_top he)
  rw [Form.power, h]
  exact hs

/-! ## The ways -/

/-- `Long` and, for `M = β^n`, `Twos`: a number is what is left of it. -/
def plain (M : Nat) : Form where
  mul a b := a * b % M
  Is r y := r = y % M
  mul_is := by intro r s x y h h'; subst h h'; exact (Nat.mul_mod x y M).symm

theorem plain_right {M w b e : Nat} (hw : 1 ≤ w) (he : 0 < e) : (plain M).power w (b % M) e = b ^ e % M :=
  power_right (F := plain M) (y := b) rfl hw he

/-- `(0..n).rev().fold(r, f)`. -/
def down (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r => down f i (f r i)

/-- `modulo_word`: a number `x` is `x·2^s`. -/
def word (s b e m : Nat) : Nat :=
  let times x y := x / 2 ^ s * y % (m * 2 ^ s)
  down (fun r i => if e / 2 ^ i % 2 = 1 then times (times r r) (b % m * 2 ^ s) else times r r) (bits e) (1 % m * 2 ^ s) / 2 ^ s

/-- What `div_2by1` needs: the high half of such a product is below the divisor, `m·2^s`, which a word holds. -/
theorem word_fits {s m x y B : Nat} (h : m * 2 ^ s ≤ B) (hx : x < m * 2 ^ s) (hy : y < m * 2 ^ s) : x / 2 ^ s * y / B < m * 2 ^ s := by
  have h2 : 0 < 2 ^ s := Nat.two_pow_pos s
  have h1 : x / 2 ^ s < m := (Nat.div_lt_iff_lt_mul h2).2 hx
  have h3 : m ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right _ h2) h
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  rw [Nat.mul_comm (m * 2 ^ s)]
  exact Nat.mul_lt_mul_of_lt_of_lt (by omega) hy

theorem word_right (s b e m : Nat) : word s b e m = b ^ e % m := by
  have h2 : 0 < 2 ^ s := Nat.two_pow_pos s
  have times (x y : Nat) : x % m * 2 ^ s / 2 ^ s * (y % m * 2 ^ s) % (m * 2 ^ s) = x * y % m * 2 ^ s := by
    rw [Nat.mul_div_cancel _ h2, ← Nat.mul_assoc, Nat.mul_mod_mul_right, ← Nat.mul_mod]
  have step (i : Nat) (r : Nat) (h : r = b ^ (e / 2 ^ i) % m * 2 ^ s) :
      down (fun r i => if e / 2 ^ i % 2 = 1 then r / 2 ^ s * r % (m * 2 ^ s) / 2 ^ s * (b % m * 2 ^ s) % (m * 2 ^ s)
        else r / 2 ^ s * r % (m * 2 ^ s)) i r = b ^ e % m * 2 ^ s := by
    induction i generalizing r with
    | zero => simpa [down] using h
    | succ i ih =>
      refine ih _ ?_
      subst h
      have : e / 2 ^ i = 2 * (e / 2 ^ (i + 1)) + e / 2 ^ i % 2 := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
      dsimp only
      rw [times, ← Nat.pow_add, ← Nat.two_mul]
      split <;> rename_i hd
      · rw [times, ← Nat.pow_succ]
        rw [hd] at this
        rw [this]
      · rw [show e / 2 ^ i % 2 = 0 by omega, Nat.add_zero] at this
        rw [this]
  have start : e / 2 ^ bits e = 0 := by
    by_cases he : e = 0
    · simp [he]
    · exact (bits_top (by omega)).1
  simp only [word]
  rw [step (bits e) _ (by rw [start, Nat.pow_zero]), Nat.mul_div_cancel _ h2]

theorem coprime_pow_two {m : Nat} (h : m % 2 = 1) (k : Nat) : Nat.Coprime m (2 ^ k) := by
  apply Nat.Coprime.pow_right
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h]
  exact Nat.gcd_one_left 2

/-- A word's numbers. -/
@[irreducible] def β : Nat := 2 ^ 64

theorem β_is : β = 2 ^ 64 := by unfold β; rfl
theorem β_pos : 0 < β := by rw [β_is]; exact Nat.two_pow_pos 64
theorem β_big : 1 < β := by rw [β_is]; exact Nat.one_lt_two_pow (by decide)
theorem β_pow (n : Nat) : β ^ n = 2 ^ (64 * n) := by rw [β_is, Nat.pow_mul]
theorem coprime_β {m : Nat} (h : m % 2 = 1) (n : Nat) : Nat.Coprime m (β ^ n) := β_pow n ▸ coprime_pow_two h _

/-- What `from_below` does: for an odd `m`, a number of `n` limbs that's `t` modulo `β^n` when it's multiplied by `m`. -/
def FromBelow (below : Nat → Nat → Nat → Nat) : Prop := ∀ m n t, m % 2 = 1 → Same (β ^ n) (below m n t * m) t ∧ below m n t < β ^ n

/-- What an odd modulus of the limbs `m` needs: `inverse` is `-1/m` modulo `β^4` (`Odd`). -/
structure Modulus (inverse m : List Nat) : Prop where
  inverseLimbs : Limbs β inverse
  limbs : Limbs β m
  four : inverse.length = 4
  isInverse : β ^ inverse.length ∣ value β m * value β inverse + 1
  odd : value β m % 2 = 1

/-- What the reduction by halves needs (`ByHalves`): `whole`, which is `−1/m` modulo `β^n`, the lower half of a product (`halves.rs`) and a product
modulo `β^w − 1` (`fft.rs`'s `wrapped`) for a `w` of `n` to `2n` limbs (`turn` more; `wide` takes 0 or 1), as they're taken here, and proved in
`proofs/big-numbers` (`mulLow_right`, `wrappedF_right`). -/
structure Halves (m : List Nat) where
  whole : Nat
  low : Nat → Nat → Nat
  turn : Nat
  wrap : Nat → Nat → Nat
  isInverse : β ^ m.length ∣ value β m * whole + 1
  lowRight : ∀ x y, low x y = x * y % β ^ m.length
  turnLe : turn ≤ m.length
  wrapRight : ∀ x y, wrap x y = x * y % (β ^ m.length * β ^ turn - 1)

/-- `Odd::reduce` from the lowest limb up, or `ByHalves::reduce` where there's what that needs (`modulo_odd` chooses). -/
def reduceBy (inverse m : List Nat) : Option (Halves m) → Nat → Nat
  | none, t => reduce β inverse m (limbs β (2 * m.length) t)
  | some v, t => byHalves (β ^ m.length) (β ^ v.turn) (value β m) v.whole v.low v.wrap t

theorem reduceBy_right {inverse m : List Nat} (h : Modulus inverse m) (hv : Option (Halves m)) {t : Nat} (ht : t < β ^ (2 * m.length)) :
    reduceBy inverse m hv t < β ^ m.length ∧ Same (value β m) (β ^ m.length * reduceBy inverse m hv t) t
      ∧ (t < β ^ m.length → reduceBy inverse m hv t ≤ value β m) := by
  cases hv with
  | none =>
    obtain ⟨tv, tl, ts⟩ := limbs_right β_pos (2 * m.length) t
    obtain ⟨lt, same, least⟩ := reduce_right β_big h.inverseLimbs h.limbs h.four h.isInverse ts tl
    rw [tv, Nat.mod_eq_of_lt ht] at same least
    exact ⟨lt, same, least⟩
  | some v =>
    have m0 : 0 < m.length := by
      apply Decidable.byContradiction; intro z
      have : m = [] := List.eq_nil_of_length_eq_zero (by omega)
      have := h.odd; subst_vars; simp [value] at this
    have B2 : 3 ≤ β ^ m.length := by
      have := Nat.pow_le_pow_right β_pos (show 1 ≤ m.length by omega)
      have : 3 ≤ β := by rw [β_is]; decide
      simp at *; omega
    have := byHalves_right B2 (Nat.pow_pos β_pos) (Nat.pow_dvd_pow β v.turnLe) (by have := h.odd; omega) (value_lt h.limbs) v.isInverse v.lowRight
      v.wrapRight
      (by rwa [Nat.two_mul, Nat.pow_add] at ht)
    exact this

/-- Modulo that number: `r` stands for `y` if it's `y·β^n`, and has `n` limbs. -/
def montgomery {inverse m : List Nat} (h : Modulus inverse m) (hv : Option (Halves m)) : Form where
  mul a b := reduceBy inverse m hv (a * b)
  Is r y := r < β ^ m.length ∧ Same (value β m) r (y * β ^ m.length)
  mul_is := by
    intro r s x y ⟨hr, hx⟩ ⟨hs, hy⟩
    have : r * s < β ^ (2 * m.length) := by
      rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hr hs
    obtain ⟨lt, same, _⟩ := reduceBy_right h hv this
    exact ⟨lt, Same.cancel (same.trans ((hx.mul hy).trans ⟨0, by push_cast; grind⟩)) (coprime_β h.odd _)⟩

/-- `inverse`, as `modulo_odd` makes it: of four limbs of ones, which are -1. -/
def inverse (below : Nat → Nat → Nat → Nat) (m : List Nat) : List Nat := limbs β 4 (below (value β m) 4 (β ^ 4 - 1))

theorem modulus {below : Nat → Nat → Nat → Nat} (hb : FromBelow below) {m : List Nat} (hm : Limbs β m) (h : value β m % 2 = 1) : Modulus (inverse below m) m := by
  obtain ⟨v, l, s⟩ := limbs_right β_pos 4 (below (value β m) 4 (β ^ 4 - 1))
  obtain ⟨⟨c, d⟩, lt⟩ := hb (value β m) 4 (β ^ 4 - 1) h
  refine ⟨s, hm, l, ?_, h⟩
  rw [inverse, l, v, Nat.mod_eq_of_lt lt]
  have pos : 0 < β ^ 4 := Nat.pow_pos β_pos
  generalize below (value β m) 4 (β ^ 4 - 1) = i at *
  generalize β ^ 4 = B at *
  apply Int.ofNat_dvd.1
  refine ⟨c + 1, ?_⟩
  have : ((B - 1 : Nat) : Int) = B - 1 := by omega
  rw [this] at d
  push_cast at d ⊢
  grind

/-- `whole`, as `modulo_odd` makes it from so many limbs of the modulus on: of `n` limbs of ones, which are -1. -/
def halvesOf {below : Nat → Nat → Nat → Nat} (hb : FromBelow below) {m : List Nat} (h : value β m % 2 = 1) (low : Nat → Nat → Nat) (turn : Nat)
    (wrap : Nat → Nat → Nat) (hl : ∀ x y, low x y = x * y % β ^ m.length) (ht : turn ≤ m.length)
    (hw : ∀ x y, wrap x y = x * y % (β ^ m.length * β ^ turn - 1)) : Halves m where
  whole := below (value β m) m.length (β ^ m.length - 1)
  low := low
  wrap := wrap
  isInverse := by
    obtain ⟨⟨c, d⟩, lt⟩ := hb (value β m) m.length (β ^ m.length - 1) h
    have pos : 0 < β ^ m.length := Nat.pow_pos β_pos
    generalize below (value β m) m.length (β ^ m.length - 1) = i at *
    generalize β ^ m.length = B at *
    apply Int.ofNat_dvd.1
    refine ⟨c + 1, ?_⟩
    have : ((B - 1 : Nat) : Int) = B - 1 := by omega
    rw [this] at d
    push_cast at d ⊢
    grind
  turn := turn
  lowRight := hl
  turnLe := ht
  wrapRight := hw

/-- `modulo_odd`. -/
def odd (w b e : Nat) {inverse m : List Nat} (h : Modulus inverse m) (hv : Option (Halves m)) : Nat :=
  let r := (montgomery h hv).power w (b * β ^ m.length % value β m) e
  let r := reduceBy inverse m hv r
  if r < value β m then r else r - value β m

theorem odd_right {w b e : Nat} {inverse m : List Nat} (h : Modulus inverse m) (hv : Option (Halves m)) (hw : 1 ≤ w) (he : 0 < e) :
    odd w b e h hv = b ^ e % value β m := by
  have pos : 0 < value β m := by have := h.odd; omega
  have start : (montgomery h hv).Is (b * β ^ m.length % value β m) b :=
    ⟨Nat.lt_trans (Nat.mod_lt _ pos) (value_lt h.limbs), Same.of_mod _ _⟩
  obtain ⟨pl, ps⟩ := power_right start hw he
  simp only [odd]
  generalize (montgomery h hv).power w (b * β ^ m.length % value β m) e = r at *
  have : r < β ^ (2 * m.length) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.lt_of_lt_of_le pl (Nat.le_mul_of_pos_left _ (Nat.pow_pos β_pos))
  obtain ⟨_, same, least⟩ := reduceBy_right h hv this
  have least := least pl
  have ps : Same (value β m) r (β ^ m.length * b ^ e) := by rwa [Nat.mul_comm] at ps
  have right := (Same.cancel (same.trans ps) (coprime_β h.odd _)).mod_eq pos
  generalize reduceBy inverse m hv r = x at *
  split
  · rw [← right, Nat.mod_eq_of_lt (by assumption)]
  · have : x = value β m := by omega
    rw [← right, this, Nat.mod_self, Nat.sub_self]

/-- `modulo_even`, from the powers `y` modulo the odd part and `z` modulo `β^n`. -/
def even (below : Nat → Nat → Nat → Nat) (n twos odd y z : Nat) : Nat :=
  let q := (z + (β ^ n - y % β ^ n)) % β ^ n
  y + odd * (below odd n q % 2 ^ twos)

theorem even_right {below : Nat → Nat → Nat → Nat} (hb : FromBelow below) {n twos odd p : Nat} (ho : odd % 2 = 1) (hn : twos ≤ 64 * n) :
    even below n twos odd (p % odd) (p % β ^ n) = p % (odd * 2 ^ twos) := by
  have pos : 0 < odd := by omega
  have hβ : 0 < β ^ n := Nat.pow_pos β_pos
  simp only [even]
  generalize hq : (p % β ^ n + (β ^ n - p % odd % β ^ n)) % β ^ n = q
  obtain ⟨d, _⟩ := hb odd n q ho
  generalize below odd n q = t at *
  have modOdd : Same odd (p % odd + odd * (t % 2 ^ twos)) p :=
    Same.trans ⟨(t % 2 ^ twos : Nat), by push_cast; grind⟩ (Same.of_mod odd p)
  have d2 : 2 ^ twos ∣ β ^ n := by rw [β_pow]; exact Nat.pow_dvd_pow 2 hn
  have modTwo : Same (2 ^ twos) (p % odd + odd * (t % 2 ^ twos)) p := by
    refine ((Same.refl _ _).add ((Same.refl _ _).mul (Same.of_mod _ t))).trans (Same.of_dvd ?_ d2)
    have h1 := hq ▸ Same.of_mod (β ^ n) (p % β ^ n + (β ^ n - p % odd % β ^ n))
    have h2 := Same.of_mod (β ^ n) (p % odd)
    have h3 := Same.of_mod (β ^ n) p
    have hl := Nat.mod_lt (p % odd) hβ
    generalize β ^ n = B at *
    have e : ((p % B + (B - p % odd % B) : Nat) : Int) = (p % B : Nat) + ((B : Int) - (p % odd % B : Nat)) := by omega
    obtain ⟨a, h1⟩ := h1
    obtain ⟨b, h2⟩ := h2
    obtain ⟨c, h3⟩ := h3
    obtain ⟨f, d⟩ := d
    rw [e] at h1
    push_cast at d
    refine ⟨f + a + c + 1 - b, ?_⟩
    push_cast
    grind
  have same := modOdd.both modTwo (coprime_pow_two ho twos)
  have small : p % odd + odd * (t % 2 ^ twos) < odd * 2 ^ twos := by
    have h1 := Nat.mod_lt p pos
    have h2 : odd * (t % 2 ^ twos + 1) ≤ odd * 2 ^ twos := Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Nat.mul_succ] at h2
    omega
  rw [← same.mod_eq (Nat.mul_pos pos (Nat.two_pow_pos _)), Nat.mod_eq_of_lt small]

/-- `u64::trailing_zeros` (with 64): how often two divides `x`, `k` times at most, and `k` for 0. -/
def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if x % 2 = 1 then 0 else trailing k (x / 2) + 1

theorem trailing_dvd : ∀ k x, 2 ^ trailing k x ∣ x ∧ trailing k x ≤ k
  | 0, x => by simp [trailing]
  | k + 1, x => by
    simp only [trailing]
    split
    · simp
    · obtain ⟨⟨c, h⟩, le⟩ := trailing_dvd k (x / 2)
      refine ⟨⟨c, ?_⟩, by omega⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← h]
      omega

/-- **The twos of the lowest limb divide the whole number.** -/
theorem lowest_twos (b : Nat) : 2 ^ trailing 64 (b % β) ∣ b := by
  obtain ⟨low, le⟩ := trailing_dvd 64 (b % β)
  have high : 2 ^ trailing 64 (b % β) ∣ β := Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (by rw [β_is]; exact Nat.dvd_refl _)
  have both := Nat.dvd_add (Nat.dvd_trans high (Nat.dvd_mul_right β (b / β))) low
  rwa [Nat.div_add_mod] at both

/-- `modulo_twos`: a power modulo `β^n`, which is 0 where the twos of `b`'s lowest limb alone, for each of its `e` times, make it a multiple of `β^n`. -/
def twos (w n b e : Nat) : Nat :=
  let v := trailing 64 (b % β)
  if 0 < v ∧ 64 * n ≤ e * v then 0 else if n = 1 then word 0 b e β else (plain (β ^ n)).power w (b % β ^ n) e

theorem twos_right {w n b e : Nat} (hw : 1 ≤ w) (he : 0 < e) : twos w n b e = b ^ e % β ^ n := by
  have hv := lowest_twos b
  simp only [twos]
  generalize trailing 64 (b % β) = v at *
  split
  · rename_i h
    have d : β ^ n ∣ b ^ e := by
      rw [β_pow]
      refine Nat.dvd_trans (Nat.pow_dvd_pow 2 h.2) ?_
      rw [Nat.mul_comm, Nat.pow_mul]
      exact (Nat.pow_dvd_pow_iff (by omega)).2 hv
    exact (Nat.mod_eq_zero_of_dvd d).symm
  · split
    · rename_i h
      subst h
      rw [word_right, Nat.pow_one]
    · exact plain_right hw he

/-- A power of two alone (`modulo_even` without an odd part): what's below it of the power modulo `β^n`. -/
theorem twos_alone {w n b e k : Nat} (hw : 1 ≤ w) (he : 0 < e) (hk : k ≤ 64 * n) : twos w n b e % 2 ^ k = b ^ e % 2 ^ k := by
  rw [twos_right hw he, β_pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

/-! ## All of it: `pow_mod_mag` -/

/-- The ways among which `pow_mod_mag` chooses, for a modulus: by its length and by whether it's odd. An even one's odd part goes by one of them again. -/
inductive Way : Nat → Type where
  | word (s m : Nat) : Way m
  | few (m : Nat) : Way m
  | odd (m : List Nat) (limbs : Limbs β m) (isOdd : value β m % 2 = 1) (halves : Option (Halves m)) : Way (value β m)
  | two (n k : Nat) (fits : k ≤ 64 * n) : Way (2 ^ k)
  | even (n twos : Nat) {part : Nat} (isOdd : part % 2 = 1) (fits : twos ≤ 64 * n) (way : Way part) : Way (part * 2 ^ twos)

/-- What each gives, taking up to `w` digits of the exponent at once. -/
def Way.gives {below : Nat → Nat → Nat → Nat} (hb : FromBelow below) (w b e : Nat) : {m : Nat} → Way m → Nat
  | _, .word s m => PowersModulo.word s b e m
  | _, .few m => (PowersModulo.plain m).power w (b % m) e
  | _, .odd _ hl ho hv => PowersModulo.odd w b e (modulus hb hl ho) hv
  | _, .two n k _ => PowersModulo.twos w n b e % 2 ^ k
  | _, .even n twos (part := part) _ _ way => PowersModulo.even below n twos part (way.gives hb w b e) (PowersModulo.twos w n b e)

/-- **Whichever way `pow_mod_mag` takes for a modulus, it gives `b ^ e % m`** (for an `e` above 0; `pow_zero_right` has the other). -/
theorem pow_mod_right {below : Nat → Nat → Nat → Nat} (hb : FromBelow below) {w b e m : Nat} (hw : 1 ≤ w) (he : 0 < e) (way : Way m) :
    way.gives hb w b e = b ^ e % m := by
  induction way with
  | word s m => exact word_right s b e m
  | few m => exact plain_right hw he
  | odd m hl ho hv => exact odd_right (modulus hb hl ho) hv hw he
  | two n k fits => exact twos_alone hw he fits
  | even n twos ho fits way ih => simp only [Way.gives]; rw [ih, twos_right hw he, even_right hb ho fits]

/-- The exponent 0, for a modulus of two limbs or more. (A word's way takes that, too.) -/
theorem pow_zero_right {b m : Nat} (hm : 1 < m) : b ^ 0 % m = 1 := by rw [Nat.pow_zero, Nat.mod_eq_of_lt hm]

end PowersModulo

/-! The functions here give numbers: an odd modulus of two limbs, `2^64·7 + 5`, from the lowest limb up and by halves; a word; an even one of three
limbs, `(2^64·7 + 5)·2^70`; and `2^70` alone, of `b` and of `8·b`, whose own twos make it 0 from an exponent of 43 on. -/
section
open PowersModulo
def m : List Nat := [5, 7]
theorem m_limbs : Limbs β m := by
  rw [β_is]
  intro x hx
  simp only [m, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega
theorem m_odd : value β m % 2 = 1 := by rw [β_is]; decide
def b : Nat := 3 ^ 100
/-- What `from_below` gives, a binary digit after the other: each is as `m`, which is odd, needs it. -/
def digits (m t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => let r := digits m t k; r + 2 ^ k * (((t : Int) - r * m) / 2 ^ k % 2).toNat
theorem digits_right {m t : Nat} (odd : m % 2 = 1) (k : Nat) : (∃ c : Int, (t : Int) - digits m t k * m = 2 ^ k * c) ∧ digits m t k < 2 ^ k := by
  induction k with
  | zero => exact ⟨⟨t, by simp [digits]⟩, by simp [digits]⟩
  | succ k ih =>
    obtain ⟨⟨c, h⟩, lt⟩ := ih
    have pos : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
    simp only [digits, h, Int.mul_ediv_cancel_left _ (Int.ne_of_gt pos), Nat.pow_succ, Int.pow_succ]
    have d : (c % 2).toNat = 0 ∧ c % 2 = 0 ∨ (c % 2).toNat = 1 ∧ c % 2 = 1 := by omega
    obtain ⟨h1, hm⟩ : ∃ h : Int, (m : Int) = 2 * h + 1 := ⟨m / 2, by omega⟩
    rcases d with ⟨d, e⟩ | ⟨d, e⟩ <;> rw [d]
    · exact ⟨⟨c / 2, by push_cast; have : c = 2 * (c / 2) := by omega
                        grind⟩, by omega⟩
    · exact ⟨⟨c / 2 - h1, by push_cast; have : c = 2 * (c / 2) + 1 := by omega
                             grind⟩, by omega⟩
theorem digits_below : FromBelow fun m n t => digits m t (64 * n) := by
  intro m n t odd
  obtain ⟨⟨c, h⟩, lt⟩ := digits_right (t := t) odd (64 * n)
  rw [β_pow]
  exact ⟨⟨-c, by push_cast; grind⟩, lt⟩
#guard [0, 1, 2, 3, 26, 777].all fun e => [1, 2, 4, 7].all fun w =>
  (e = 0 || (Way.odd m m_limbs m_odd none).gives digits_below w b e = b ^ e % value β m) && (Way.word 5 1000003).gives digits_below w b e = b ^ e % 1000003
    && (e = 0 || (Way.even 2 70 m_odd (by decide) (Way.odd m m_limbs m_odd none)).gives digits_below w b e = b ^ e % (value β m * 2 ^ 70))
    && (e = 0 || (Way.even 1 3 m_odd (by decide) (Way.odd m m_limbs m_odd none)).gives digits_below w b e = b ^ e % (value β m * 2 ^ 3))
    && (e = 0 || (Way.two 2 70 (by decide)).gives digits_below w b e = b ^ e % 2 ^ 70)
    && (e = 0 || (Way.two 2 70 (by decide)).gives digits_below w (8 * b) e = (8 * b) ^ e % 2 ^ 70)
    && (e = 0 || (Way.few (value β m * 2 ^ 70)).gives digits_below w b e = b ^ e % (value β m * 2 ^ 70))
    && (e = 0 || (Way.odd m m_limbs m_odd (some (halvesOf digits_below m_odd (fun x y => x * y % β ^ 2) 0 (fun x y => x * y % (β ^ 2 * β ^ 0 - 1))
      (fun _ _ => rfl) (by decide) (fun _ _ => rfl)))).gives digits_below w b e = b ^ e % value β m)
    && (e = 0 || (Way.odd m m_limbs m_odd (some (halvesOf digits_below m_odd (fun x y => x * y % β ^ 2) 1 (fun x y => x * y % (β ^ 2 * β ^ 1 - 1))
      (fun _ _ => rfl) (by decide) (fun _ _ => rfl)))).gives digits_below w b e = b ^ e % value β m)
end

#print axioms PowersModulo.pow_mod_right
#print axioms PowersModulo.pow_zero_right
#print axioms PowersModulo.lowest_twos
#print axioms PowersModulo.twos_right
#print axioms PowersModulo.twos_alone
#print axioms PowersModulo.addMul_right
#print axioms PowersModulo.reduce_right
#print axioms PowersModulo.byHalves_right
#print axioms PowersModulo.in_the_table
#print axioms PowersModulo.word_fits

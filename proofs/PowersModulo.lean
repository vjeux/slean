/-!
# `Nat.powMod`: `b ^ e % m` without a division at each step

`engines/slean-base/src/mag/pow_mod.rs` computes it as GMP does in Lean: it divides at the beginning, and then a product is brought back to the
length of the modulus by two more products (P. Montgomery's way, for an odd modulus), or by cutting it off (for a power of two); an even modulus goes
by its odd part and its power of two; and several digits of the exponent are taken at once. Lean's own definition squares and divides at each digit
(`Nat.powMod_def` says that it is `b ^ e % m`). Here is proved that every way gives that number (`pow_mod_right`), for all `b`, `e` and `m`:

* **`add_mul`, the row of products on which all products and Montgomery's way stand, limb by limb** (`addMul_right`): any number of limbs at once, each
  half of each product and each carry; and that the one sum that isn't looked at for a carry has none. With it the schoolbook's product (`school_right`),
  however it takes the shorter number to pieces.
* **Montgomery's way, on limbs** (`reduce_right`): four at a time and then the rest, what goes above a block being put where the block was and added in
  the end; that the result has the modulus' length and is `t/β^n`; and that it's the modulus at most for a `t` of that length, so that the last step has to
  take it off once at most. The code has the sum in `n` limbs and a carry, and takes `m` off where there's a carry, without a look at the borrow: the two
  are one another's.
* **The inverse** of an odd word by five rounds, each of which doubles the digits that are right (`wordInverse_right`), and that of more limbs from it
  (`toZero_right`).
* **The digits of the exponent** (`power_right`), for any width, whatever numbers are multiplied: an odd power's place is in the table (`in_the_table`).
* **A word** as a modulus (`word_right`), with the product that `div_2by1` is given (`word_fits`); and an even modulus (`even_right`).

**What's taken as it says it is, and tested:** the longer products (`products_are_the_schoolbooks`: halves of a square, Karatsuba's, Toom's), a division
(`divrem_identity`, `recursive_division_matches_schoolbook`), `div_2by1`, and sums, differences and shifts of limbs. That the Rust code is what stands
here: by the table below, which `cargo xtask proof-check` holds against the code, and by `powers_modulo_are_by_definition`, which compares it with squares
and divisions, for each kind of modulus at each length at which another way begins.

What chooses among the ways (the length `LONG`, `width`, the lengths that the compiler knows) can choose as it likes: `Way` has them all.

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `products`, `carries`, `limb`, `addMul` | `engines/slean-base/src/mag/mul.rs` `add_mul` | `e26cccd6` |
| `school` | `engines/slean-base/src/mag/mul.rs` `school` | `1255d0d3` |
| `round`, `wordInverse`, `minusInverse`, `toZero` | `engines/slean-base/src/mag/pow_mod.rs` `take_to_zero` | `513ec05f` |
| `lowest`, `clear` | `engines/slean-base/src/mag/pow_mod.rs` `Odd::clear` | `7bd47a86` |
| `clears`, `reduce` | `engines/slean-base/src/mag/pow_mod.rs` `Odd::reduce` | `7ad85ee4` |
| `plain` | `engines/slean-base/src/mag/pow_mod.rs` `Twos::reduce` | `57b13230` |
| `plain` | `engines/slean-base/src/mag/pow_mod.rs` `Long::reduce` | `ce068894` |
| `plain`: `b % m` | `engines/slean-base/src/mag/pow_mod.rs` `rest` | `f1543e02` |
| `Form.mul` | `engines/slean-base/src/mag/pow_mod.rs` `times` | `8e808a7d` |
| `Form.mul` | `engines/slean-base/src/mag/pow_mod.rs` `product` | `6d4ad945` |
| `Form.square` | `engines/slean-base/src/mag/pow_mod.rs` `square` | `58658d24` |
| `scan`, `next`, `Form.odd`, `Form.loop`, `Form.power` | `engines/slean-base/src/mag/pow_mod.rs` `power` | `23bfe917` |
| `w`, any above 0 | `engines/slean-base/src/mag/pow_mod.rs` `width` | `5686f916` |
| `down`, `word` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_word` | `cb718559` |
| `inverse`, `odd` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_odd` | `c7bd7a4f` |
| `even` | `engines/slean-base/src/mag/pow_mod.rs` `modulo_even` | `cd804884` |
| `Way`; `pow_zero_right` | `engines/slean-base/src/mag/pow_mod.rs` `pow_mod_mag` | `79c4277d` |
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

/-- `school`: `a` times the limbs of `b`, in the pieces that it takes. The lowest limbs of what's there are done after each. -/
def school (β : Nat) (a : List Nat) : List (List Nat) → List Nat → List Nat
  | [], r => r
  | x :: xs, r =>
    let s := addMul β x (List.replicate x.length 0) r a
    (s.1 ++ s.2).take x.length ++ school β a xs ((s.1 ++ s.2).drop x.length)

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

/-! ## Montgomery's reduction: `take_to_zero`, `Odd::clear`, `Odd::reduce` -/

/-- One round: of an inverse that's right in `k` binary digits, one that's right in twice as many. -/
theorem round_right {m x k : Nat} (h : ((2 ^ k : Nat) : Int) ∣ x * m - 1) (y : Nat) {B : Nat} (hk : 2 ^ (2 * k) ∣ B)
    (hy : (B : Int) ∣ (y : Int) - x * (2 - x * m)) : ((2 ^ (2 * k) : Nat) : Int) ∣ y * m - 1 := by
  obtain ⟨c, h⟩ := h
  have hk : ((2 ^ (2 * k) : Nat) : Int) ∣ (B : Int) := by exact_mod_cast hk
  obtain ⟨d, hy⟩ := Int.dvd_trans hk hy
  refine ⟨d * m - c * c, ?_⟩
  have e : ((2 ^ (2 * k) : Nat) : Int) = (2 ^ k : Nat) * (2 ^ k : Nat) := by rw [Nat.two_mul, Nat.pow_add]; push_cast; rfl
  rw [e] at hy ⊢
  grind

/-- `x.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(m0)))`. -/
def round (β m0 x : Nat) : Nat := x * ((2 + (β - x * m0 % β)) % β) % β

theorem round_is {β m0 x : Nat} (hβ : 0 < β) : (β : Int) ∣ (round β m0 x : Int) - x * (2 - x * m0) := by
  have h1 := Same.of_mod β (x * ((2 + (β - x * m0 % β)) % β))
  have h2 := (Same.refl β x).mul (Same.of_mod β (2 + (β - x * m0 % β)))
  have h3 := Same.of_mod β (x * m0)
  obtain ⟨a, h1⟩ := h1.trans h2
  obtain ⟨b, h3⟩ := h3
  have hlt := Nat.mod_lt (x * m0) hβ
  have e : ((2 + (β - x * m0 % β) : Nat) : Int) = 2 + (β - (x * m0 % β : Nat)) := by omega
  refine ⟨a + x * (1 - b), ?_⟩
  simp only [round]
  have e' : ((x * (2 + (β - x * m0 % β)) : Nat) : Int) = x * (2 + (β - (x * m0 % β : Nat))) := by
    rw [← e]; push_cast; rfl
  rw [e'] at h1
  have h3 : ((x * m0 % β : Nat) : Int) = x * m0 + β * b := by push_cast at h3 ⊢; omega
  rw [h3] at h1
  grind

/-- `(0..5).fold(m0, ..)`: `1/m0` modulo a word's `2^64`. -/
def wordInverse (m0 : Nat) : Nat := (List.range 5).foldl (fun x _ => round (2 ^ 64) m0 x) m0

theorem wordInverse_right {m0 : Nat} (h : m0 % 2 = 1) : ((2 ^ 64 : Nat) : Int) ∣ wordInverse m0 * m0 - 1 := by
  have h0 : ((2 ^ 3 : Nat) : Int) ∣ (m0 : Int) * m0 - 1 := by
    have : (m0 * m0) % 8 = 1 := by
      have : m0 % 8 = 1 ∨ m0 % 8 = 3 ∨ m0 % 8 = 5 ∨ m0 % 8 = 7 := by omega
      rw [Nat.mul_mod]
      rcases this with h | h | h | h <;> simp [h]
    have e := Nat.div_add_mod (m0 * m0) 8
    refine ⟨(m0 * m0 / 8 : Nat), ?_⟩
    have : ((m0 * m0 : Nat) : Int) = 8 * (m0 * m0 / 8 : Nat) + 1 := by omega
    push_cast at this ⊢
    omega
  have step {x k : Nat} (h : ((2 ^ k : Nat) : Int) ∣ x * m0 - 1) (hk : 2 * k ≤ 64) :
      ((2 ^ (2 * k) : Nat) : Int) ∣ (round (2 ^ 64) m0 x : Nat) * m0 - 1 :=
    round_right h _ (Nat.pow_dvd_pow 2 hk) (round_is (by decide))
  have h1 := step h0 (by decide)
  have h2 := step h1 (by decide)
  have h3 := step h2 (by decide)
  have h4 := step h3 (by decide)
  -- (48 digits are more than the 32 that the last round needs)
  have h4 : ((2 ^ 32 : Nat) : Int) ∣ _ := Int.dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 (by decide)) h4
  exact step h4 (by decide)

/-- `take_to_zero`, for the number `t` of `n` limbs: in each round the lowest limb of what's left goes to 0 by `q` times `m`. -/
def toZero (β k m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, t =>
    let q := t % β * k % β
    q + β * toZero β k m n ((t + q * m) % β ^ (n + 1) / β)

/-- Times `m` and with `t` it's 0 modulo `β^n`, and it has `n` limbs. `k` is `-1/m` modulo `β`. -/
theorem toZero_right {β k m : Nat} (hβ : 0 < β) (hk : β ∣ m * k + 1) (n t : Nat) :
    β ^ n ∣ t + toZero β k m n t * m ∧ toZero β k m n t < β ^ n := by
  induction n generalizing t with
  | zero => simp [toZero]
  | succ n ih =>
    generalize hq : t % β * k % β = q
    generalize ht : (t + q * m) % β ^ (n + 1) / β = t'
    obtain ⟨⟨c, h⟩, l⟩ := ih t'
    have hqβ : q < β := hq ▸ Nat.mod_lt _ hβ
    -- the lowest limb is 0
    have z : β ∣ t + q * m := by
      have h1 : Same β (t + q * m) (t % β + t % β * k * m) :=
        (Same.of_mod β t).symm.add ((hq ▸ Same.of_mod β (t % β * k)).mul (Same.refl β m))
      have h2 : β ∣ t % β + t % β * k * m := by
        obtain ⟨d, hd⟩ := hk; exact ⟨t % β * d, by grind⟩
      have := h1.mod_eq hβ
      exact Nat.dvd_of_mod_eq_zero (this.trans (Nat.mod_eq_zero_of_dvd h2))
    have e : t + q * m = β ^ (n + 1) * ((t + q * m) / β ^ (n + 1)) + β * t' := by
      have h1 := Nat.div_add_mod (t + q * m) (β ^ (n + 1))
      have h2 : β ∣ (t + q * m) % β ^ (n + 1) := (Nat.dvd_mod_iff (Nat.dvd_mul_left β (β ^ n))).2 z
      rw [← ht, Nat.mul_div_cancel' h2, h1]
    simp only [toZero, hq, ht]
    constructor
    · refine ⟨(t + q * m) / β ^ (n + 1) + c, ?_⟩
      rw [Nat.pow_succ] at e ⊢
      grind
    · rw [Nat.pow_succ]
      have : β * (toZero β k m n t' + 1) ≤ β * β ^ n := Nat.mul_le_mul_left _ l
      grind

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

/-- **`school` gives the product**, in as many limbs as both have, however it takes `b` to pieces. -/
theorem school_right {β : Nat} {a : List Nat} (hβ : 0 < β) (as : Limbs β a) (b : List (List Nat)) (bs : ∀ x ∈ b, x ≠ [] ∧ Limbs β x)
    {r : List Nat} (rl : r.length = a.length) (rs : Limbs β r) :
    value β (school β a b r) = value β r + value β a * value β b.flatten ∧ (school β a b r).length = a.length + b.flatten.length := by
  induction b generalizing r with
  | nil => simp [school, value, rl]
  | cons x b ih =>
    obtain ⟨x0, xs⟩ := bs x (by simp)
    obtain ⟨v, l, n, s, t⟩ := addMul_right hβ x0 xs (above := List.replicate x.length 0) (by simp) rl (Limbs.zeros hβ _) rs as
    simp only [school]
    generalize addMul β x (List.replicate x.length 0) r a = sum at *
    have all := value_take_drop (β := β) (sum.1 ++ sum.2) x.length
    have tl : ((sum.1 ++ sum.2).take x.length).length = x.length := by simp; omega
    have dl : ((sum.1 ++ sum.2).drop x.length).length = a.length := by simp; omega
    obtain ⟨w, m⟩ := ih (fun y hy => bs y (by simp [hy])) dl ((s.append t).drop _)
    refine ⟨?_, by rw [List.length_append, m, tl, List.flatten_cons, List.length_append]; omega⟩
    rw [value_append, w, tl, List.flatten_cons, value_append]
    rw [value_append, l, tl, v, value_zeros] at all
    generalize value β ((sum.1 ++ sum.2).take x.length) = A at *
    generalize value β ((sum.1 ++ sum.2).drop x.length) = B at *
    grind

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

/-- `-1/m` modulo `β`, as `take_to_zero` has it. -/
def minusInverse (m : Nat) : Nat := (β - wordInverse (m % β) % β) % β

theorem minusInverse_right {m : Nat} (h : m % 2 = 1) : β ∣ m * minusInverse m + 1 := by
  have h1 : (β : Int) ∣ wordInverse (m % β) * (m % β : Nat) - 1 := by
    have : m % β % 2 = 1 := by rw [Nat.mod_mod_of_dvd]; exact h; rw [β_is]; exact ⟨2 ^ 63, rfl⟩
    have := wordInverse_right this
    rwa [← β_is] at this
  have h2 : Same β (minusInverse m) (β - wordInverse (m % β) % β) := Same.of_mod _ _
  have h3 := Same.of_mod β (wordInverse (m % β))
  have h4 := Same.of_mod β m
  have hl := Nat.mod_lt (wordInverse (m % β)) β_pos
  generalize minusInverse m = k at *
  generalize wordInverse (m % β) = x at *
  generalize m % β = l at *
  generalize β = B at *
  obtain ⟨a, h1⟩ := h1
  obtain ⟨b, h2⟩ := h2
  obtain ⟨c, h3⟩ := h3
  obtain ⟨d, h4⟩ := h4
  have : ((B - x % B : Nat) : Int) = B - (x % B : Nat) := by omega
  rw [this] at h2
  apply Int.ofNat_dvd.1
  refine ⟨m * b + m * (1 - c) + x * d - a, ?_⟩
  push_cast at h2 h3 ⊢
  grind

/-- What an odd modulus of the limbs `m` needs: `inverse` is `-1/m` modulo `β^4` (`Odd`). -/
structure Modulus (inverse m : List Nat) : Prop where
  inverseLimbs : Limbs β inverse
  limbs : Limbs β m
  four : inverse.length = 4
  isInverse : β ^ inverse.length ∣ value β m * value β inverse + 1
  odd : value β m % 2 = 1

/-- Modulo that number: `r` stands for `y` if it's `y·β^n`, and has `n` limbs. -/
def montgomery {inverse m : List Nat} (h : Modulus inverse m) : Form where
  mul a b := reduce β inverse m (limbs β (2 * m.length) (a * b))
  Is r y := r < β ^ m.length ∧ Same (value β m) r (y * β ^ m.length)
  mul_is := by
    intro r s x y ⟨hr, hx⟩ ⟨hs, hy⟩
    obtain ⟨tv, tl, ts⟩ := limbs_right β_pos (2 * m.length) (r * s)
    obtain ⟨lt, same, _⟩ := reduce_right β_big h.inverseLimbs h.limbs h.four h.isInverse ts tl
    have : r * s < β ^ (2 * m.length) := by
      rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hr hs
    rw [tv, Nat.mod_eq_of_lt this] at same
    exact ⟨lt, Same.cancel (same.trans ((hx.mul hy).trans ⟨0, by push_cast; grind⟩)) (coprime_β h.odd _)⟩

/-- `inverse`, as `modulo_odd` makes it. -/
def inverse (m : List Nat) : List Nat := limbs β 4 (toZero β (minusInverse (value β m)) (value β m) 4 1)

theorem modulus {m : List Nat} (hm : Limbs β m) (h : value β m % 2 = 1) : Modulus (inverse m) m := by
  obtain ⟨v, l, s⟩ := limbs_right β_pos 4 (toZero β (minusInverse (value β m)) (value β m) 4 1)
  obtain ⟨d, lt⟩ := toZero_right β_pos (minusInverse_right h) 4 1
  refine ⟨s, hm, l, ?_, h⟩
  rw [inverse, l, v, Nat.mod_eq_of_lt lt, Nat.mul_comm, Nat.add_comm]
  exact d

/-- `modulo_odd`. -/
def odd (w b e : Nat) {m : List Nat} (h : Modulus (inverse m) m) : Nat :=
  let r := (montgomery h).power w (b * β ^ m.length % value β m) e
  let r := reduce β (inverse m) m (limbs β (2 * m.length) r)
  if r < value β m then r else r - value β m

theorem odd_right {w b e : Nat} {m : List Nat} (h : Modulus (inverse m) m) (hw : 1 ≤ w) (he : 0 < e) :
    odd w b e h = b ^ e % value β m := by
  have pos : 0 < value β m := by have := h.odd; omega
  have start : (montgomery h).Is (b * β ^ m.length % value β m) b :=
    ⟨Nat.lt_trans (Nat.mod_lt _ pos) (value_lt h.limbs), Same.of_mod _ _⟩
  obtain ⟨pl, ps⟩ := power_right start hw he
  simp only [odd]
  generalize (montgomery h).power w (b * β ^ m.length % value β m) e = r at *
  obtain ⟨tv, tl, ts⟩ := limbs_right β_pos (2 * m.length) r
  obtain ⟨_, same, least⟩ := reduce_right β_big h.inverseLimbs h.limbs h.four h.isInverse ts tl
  have : r < β ^ (2 * m.length) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.lt_of_lt_of_le pl (Nat.le_mul_of_pos_left _ (Nat.pow_pos β_pos))
  rw [tv, Nat.mod_eq_of_lt this] at same least
  have least := least pl
  have ps : Same (value β m) r (β ^ m.length * b ^ e) := by rwa [Nat.mul_comm] at ps
  have right := (Same.cancel (same.trans ps) (coprime_β h.odd _)).mod_eq pos
  generalize reduce β (inverse m) m _ = x at *
  split
  · rw [← right, Nat.mod_eq_of_lt (by assumption)]
  · have : x = value β m := by omega
    rw [← right, this, Nat.mod_self, Nat.sub_self]

/-- `modulo_even`, from the powers `y` modulo the odd part and `z` modulo `β^n`. -/
def even (n twos odd y z : Nat) : Nat :=
  let q := (y % β ^ n + (β ^ n - z)) % β ^ n
  y + odd * (toZero β (minusInverse odd) odd n q % 2 ^ twos)

theorem even_right {n twos odd p : Nat} (ho : odd % 2 = 1) (hn : twos ≤ 64 * n) :
    even n twos odd (p % odd) (p % β ^ n) = p % (odd * 2 ^ twos) := by
  have pos : 0 < odd := by omega
  have hβ : 0 < β ^ n := Nat.pow_pos β_pos
  simp only [even]
  generalize hq : (p % odd % β ^ n + (β ^ n - p % β ^ n)) % β ^ n = q
  obtain ⟨d, _⟩ := toZero_right β_pos (minusInverse_right ho) n q
  generalize toZero β (minusInverse odd) odd n q = t at *
  have modOdd : Same odd (p % odd + odd * (t % 2 ^ twos)) p :=
    Same.trans ⟨(t % 2 ^ twos : Nat), by push_cast; grind⟩ (Same.of_mod odd p)
  have d2 : 2 ^ twos ∣ β ^ n := by rw [β_pow]; exact Nat.pow_dvd_pow 2 hn
  have modTwo : Same (2 ^ twos) (p % odd + odd * (t % 2 ^ twos)) p := by
    refine ((Same.refl _ _).add ((Same.refl _ _).mul (Same.of_mod _ t))).trans (Same.of_dvd ?_ d2)
    have h1 := hq ▸ Same.of_mod (β ^ n) (p % odd % β ^ n + (β ^ n - p % β ^ n))
    have h2 := Same.of_mod (β ^ n) (p % odd)
    have h3 := Same.of_mod (β ^ n) p
    have hl := Nat.mod_lt p hβ
    generalize β ^ n = B at *
    have e : ((p % odd % B + (B - p % B) : Nat) : Int) = (p % odd % B : Nat) + ((B : Int) - (p % B : Nat)) := by omega
    obtain ⟨a, h1⟩ := h1
    obtain ⟨b, h2⟩ := h2
    obtain ⟨c, h3⟩ := h3
    obtain ⟨f, d⟩ := d
    rw [e] at h1
    have d : (q : Int) + t * odd = B * f := by exact_mod_cast d
    refine ⟨f - a - b - 1 + c, ?_⟩
    push_cast
    grind
  have same := modOdd.both modTwo (coprime_pow_two ho twos)
  have small : p % odd + odd * (t % 2 ^ twos) < odd * 2 ^ twos := by
    have h1 := Nat.mod_lt p pos
    have h2 : odd * (t % 2 ^ twos + 1) ≤ odd * 2 ^ twos := Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Nat.mul_succ] at h2
    omega
  rw [← same.mod_eq (Nat.mul_pos pos (Nat.two_pow_pos _)), Nat.mod_eq_of_lt small]

/-! ## All of it: `pow_mod_mag` -/

/-- The ways among which `pow_mod_mag` chooses, for a modulus: by its length and by whether it's odd. An even one's odd part goes by one of them again. -/
inductive Way : Nat → Type where
  | word (s m : Nat) : Way m
  | long (m : Nat) : Way m
  | odd (m : List Nat) (limbs : Limbs β m) (isOdd : value β m % 2 = 1) : Way (value β m)
  | even (n twos : Nat) {part : Nat} (isOdd : part % 2 = 1) (fits : twos ≤ 64 * n) (way : Way part) : Way (part * 2 ^ twos)

/-- What each gives, taking up to `w` digits of the exponent at once. -/
def Way.gives (w b e : Nat) : {m : Nat} → Way m → Nat
  | _, .word s m => PowersModulo.word s b e m
  | _, .long m => (plain m).power w (b % m) e
  | _, .odd _ hl ho => PowersModulo.odd w b e (modulus hl ho)
  | _, .even n twos (part := part) _ _ way =>
    PowersModulo.even n twos part (way.gives w b e) ((plain (β ^ n)).power w (b % β ^ n) e)

/-- **Whichever way `pow_mod_mag` takes for a modulus, it gives `b ^ e % m`** (for an `e` above 0; `pow_zero_right` has the other). -/
theorem pow_mod_right {w b e m : Nat} (hw : 1 ≤ w) (he : 0 < e) (way : Way m) : way.gives w b e = b ^ e % m := by
  induction way with
  | word s m => exact word_right s b e m
  | long m => exact plain_right hw he
  | odd m hl ho => exact odd_right (modulus hl ho) hw he
  | even n twos ho fits way ih =>
    simp only [Way.gives]
    rw [ih, plain_right hw he, even_right ho fits]

/-- The exponent 0, for a modulus of two limbs or more. (A word's way takes that, too.) -/
theorem pow_zero_right {b m : Nat} (hm : 1 < m) : b ^ 0 % m = 1 := by rw [Nat.pow_zero, Nat.mod_eq_of_lt hm]

end PowersModulo

/-! The functions here give numbers: an odd modulus of two limbs, `2^64·7 + 5`; a word; and an even one of three limbs, `(2^64·7 + 5)·2^70`. -/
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
#guard [0, 1, 2, 3, 26, 777].all fun e => [1, 2, 4, 7].all fun w =>
  (e = 0 || (Way.odd m m_limbs m_odd).gives w b e = b ^ e % value β m) && (Way.word 5 1000003).gives w b e = b ^ e % 1000003
    && (e = 0 || (Way.even 2 70 m_odd (by decide) (Way.odd m m_limbs m_odd)).gives w b e = b ^ e % (value β m * 2 ^ 70))
end

#print axioms PowersModulo.pow_mod_right
#print axioms PowersModulo.pow_zero_right
#print axioms PowersModulo.addMul_right
#print axioms PowersModulo.school_right
#print axioms PowersModulo.reduce_right
#print axioms PowersModulo.in_the_table
#print axioms PowersModulo.word_fits

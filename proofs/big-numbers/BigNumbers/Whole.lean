import BigNumbers.Toom
import BigNumbers.Schonhage

/-!
# Every product

`product_into` with all of its ways, one in the other: the hand-written ones, the rows, Karatsuba's, Toom and Cook's in three and four pieces (`Toom.lean`),
and from some length on Schönhage and Strassen's transform (`Schonhage.lean`), which asks for shorter products in its turn. `product_right`: for any two
numbers, of any lengths, that's the product, whatever the limits are and however many pieces the transform takes. Nothing is taken as given but that the
code is what the tables of these files say, and that its room is long enough, which is tested.

The code has one more way, for numbers of 256,000 limbs and more: a transform modulo three primes (`mag/ntt.rs`), which is checked and not proved.
-/

namespace BigNumbers

/-- A number without zeros above has no more limbs than one that's no less. -/
theorem Normal.length_le {β : Nat} (hβ : 1 < β) {xs : List Nat} (h : Normal xs) {n : Nat} (lt : value β xs < β ^ n) : xs.length ≤ n := by
  apply Decidable.byContradiction; intro g
  have ne : xs ≠ [] := by intro e; subst e; simp at g
  have := h.le_value (β := β) ne
  have := Nat.pow_le_pow_right (show 0 < β by omega) (show n ≤ xs.length - 1 by omega)
  omega

/-- What the ways' choices are made by: whether two numbers are one (`ptr::eq`: two that are alike need not be), from how many limbs on which way takes a
product, and for the transform how many pieces it takes, which length its products have, and from where on it halves them. -/
structure Choices where
  same : List Nat → List Nat → Bool
  limits : Limits
  takes : List Nat → List Nat → Bool
  pick : Nat → Nat
  fermat : Nat
  most : Nat
  halves : Nat
  len : Nat → Nat → Nat

/-- What's asked of them: that the lengths have room, and that Karatsuba's way and the transform's begin where there is something to cut. -/
structure Choices.Good (c : Choices) : Prop where
  same : ∀ x y, c.same x y = true → x = y
  karatsuba : 10 ≤ c.limits.karatsuba
  rows : 0 < c.limits.rows
  fermat : 1 ≤ c.fermat
  most : c.most ≤ 61
  room : ∀ x y, 0 < y → y ≤ x → y < c.len x y
  square : ∀ x, 2 * x ≤ c.len x x

/-- `product_into`, in room for both lengths: `mul_mag` and zeros above it. Each transform asks for its products the same way, one level deeper; after as many
levels as `depth` says it would be the schoolbook that's asked, and for a `depth` of the numbers' limbs there are never so many, as each asks for shorter ones. -/
def product (c : Choices) : (depth : Nat) → List Nat → List Nat → List Nat
  | 0, a, b => schoolFrom (2 ^ 64) 1 a (List.replicate a.length 0) b
  | depth + 1, a, b =>
    let transform (x y : List Nat) : List Nat :=
      if 0 < y.length ∧ y.length ≤ x.length then
        productF 64 c.halves (shapeF c.pick c.fermat c.most) (product c depth) c.len x (if c.same x y then none else some y)
      else product c depth x y
    let p := mulMag 64 c.limits c.takes transform (fun s x y => multiply 64 c.limits (toom3 64) (toom4 64) (toom6 64) (toom42 64) (toom32 64) (toom43 64) (toom53 64) x.length s x y) (c.same a b) a b
    p ++ List.replicate (a.length + b.length - p.length) 0

/-- **Every product is the product,** whatever the choices are. -/
theorem product_right {c : Choices} (hc : c.Good) : ∀ depth, Multiplies (2 ^ 64) (product c depth)
  | 0 => by
    intro a b ha hb
    obtain ⟨v, l, m⟩ := schoolFrom_right (β := 2 ^ 64) (rows := 1) (by decide) (by decide) ha (Limbs.zeros (by decide) a.length) hb (by simp)
    simp only [product]
    exact ⟨by rw [v, value_zeros]; omega, l, m⟩
  | depth + 1 => by
    intro a b ha hb
    have ih := product_right hc depth
    simp only [product]
    obtain ⟨v, m, n⟩ := mulMag_toom_right hc.karatsuba hc.rows (takes := c.takes) (same := c.same a b) (xs := a) (ys := b)
      (transform := fun x y =>
        if 0 < y.length ∧ y.length ≤ x.length then
          productF 64 c.halves (shapeF c.pick c.fermat c.most) (product c depth) c.len x (if c.same x y then none else some y)
        else product c depth x y)
      (by
        intro x y hx hy
        split
        · rename_i g
          have shapes := shapeF_shapes (pick := c.pick) hc.fermat hc.most
          have e : (if c.same x y then none else some y : Option (List Nat)).getD x = y := by
            split
            · rename_i e; simpa using hc.same x y e
            · rfl
          obtain ⟨v, _, m⟩ := productF_right (halves := c.halves) (len := c.len) (by decide) shapes ih hc.room hc.square (b := if c.same x y then none else some y)
            hx (by intro z hz; split at hz <;> simp at hz; subst hz; exact hy) (by rw [e]; exact g.1) (by rw [e]; exact g.2)
          rw [e] at v
          exact ⟨v, m⟩
        · obtain ⟨v, _, m⟩ := ih x y hx hy
          exact ⟨v, m⟩)
      (hc.same a b) ha hb
    generalize mulMag 64 c.limits c.takes _ _ _ a b = p at *
    have lt : value (2 ^ 64) p < (2 ^ 64) ^ (a.length + b.length) := by
      rw [v, Nat.pow_add]; exact Nat.mul_lt_mul'' (value_lt ha) (value_lt hb)
    have l := n.length_le (β := 2 ^ 64) (by decide) lt
    refine ⟨?_, by simp; omega, Limbs.append.2 ⟨m, .zeros (by decide) _⟩⟩
    rw [value_append, value_zeros, v]; simp

end BigNumbers

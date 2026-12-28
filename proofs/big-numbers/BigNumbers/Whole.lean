import BigNumbers.Toom
import BigNumbers.Schonhage

/-!
# Every product

`product_into` with all of its ways, one in the other: the hand-written ones, the rows, Karatsuba's, Toom and Cook's in three and four pieces (`Toom.lean`),
and from some length on Schönhage and Strassen's transform (`Schonhage.lean`), which asks for shorter products in its turn. `product_right`: for any two
numbers, of any lengths, that's the product, whatever the limits are and however many pieces the transform takes; `everyProduct_right`: with the limits and the
lengths that the code takes. Nothing is taken as given but that the code is what the tables of these files say, and that its room is long enough, which is
tested: a step past the end of its room ends the process, and writes nowhere else.

| here | in the code | as read |
|---|---|---|
| `product`: `mulMag` with the transform in it | `engines/slean-base/src/mag/mul.rs` `product_into` | `ac9ad095` |
| `product`: `mulMag` with the transform in it | `engines/slean-base/src/mag/mul.rs` `product` | `608a5a31` |
| `Choices.code`'s `takes` | `engines/slean-base/src/mag/fft.rs` `takes` | `0c20b083` |
| `lengthF`, with any `cost` | `engines/slean-base/src/mag/fft.rs` `length` | `d257a97a` |
| `lengthFor`, with any `cost` | `engines/slean-base/src/mag/fft.rs` `length_for` | `a3d2d5fb` |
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
  halves : 2 ≤ c.limits.halves
  squareHalves : 2 ≤ c.limits.squareHalves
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
    let p := mulMag 64 c.limits c.takes transform (fun s x y => ofLength 64 c.limits x.length s x y) (fun s x y => multiply 64 c.limits (toom3 64) (toom4 64) (toom6 64) (toom42 64) (toom32 64) (toom43 64) (toom53 64) (toom63 64) (toom54 64) x.length s x y) (c.same a b) a b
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
    obtain ⟨v, m, n⟩ := mulMag_toom_right hc.karatsuba hc.rows hc.halves hc.squareHalves (takes := c.takes) (same := c.same a b) (xs := a) (ys := b)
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
    generalize mulMag 64 c.limits c.takes _ _ _ _ a b = p at *
    have lt : value (2 ^ 64) p < (2 ^ 64) ^ (a.length + b.length) := by
      rw [v, Nat.pow_add]; exact Nat.mul_lt_mul'' (value_lt ha) (value_lt hb)
    have l := n.length_le (β := 2 ^ 64) (by decide) lt
    refine ⟨?_, by simp; omega, Limbs.append.2 ⟨m, .zeros (by decide) _⟩⟩
    rw [value_append, value_zeros, v]; simp

/-! ## The code's own choices -/

/-- `min_by_key`: the first of those for which `cost` is the least. -/
def cheapest (cost : Nat → Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => match cheapest cost xs with
    | none => some x
    | some y => some (if cost x ≤ cost y then x else y)

theorem cheapest_mem {cost : Nat → Nat} {xs : List Nat} {x : Nat} (h : cheapest cost xs = some x) : x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [cheapest] at h
  | cons y ys ih =>
    simp only [cheapest] at h
    split at h
    · simp only [Option.some.injEq] at h; simp [h]
    · rename_i z e
      simp only [Option.some.injEq] at h
      split at h
      · simp [h]
      · simp [← h, ih e]

/-- Whichever is the cheapest, it's one of them, or what's taken where there's none. -/
theorem cheapest_all {cost : Nat → Nat} {xs : List Nat} {n : Nat} {p : Nat → Prop} (h : ∀ x ∈ xs, p x) (hn : p n) : p ((cheapest cost xs).getD n) := by
  cases e : cheapest cost xs with
  | none => exact hn
  | some x => exact h x (cheapest_mem e)

/-- `length`: of the multiples of a power of 2 from `n` to a quarter more, the one that takes the least time. -/
def lengthF (cost : Nat → Nat) (n : Nat) : Nat :=
  let step := 2 ^ Nat.log2 (max (n / 32) 1)
  let n := (n + step - 1) / step * step
  (cheapest cost ((List.range (n / 4 / step + 1)).map fun i => n + i * step)).getD n

theorem lengthF_room (cost : Nat → Nat) (n : Nat) : n ≤ lengthF cost n := by
  have s0 : 0 < 2 ^ Nat.log2 (max (n / 32) 1) := Nat.two_pow_pos _
  simp only [lengthF]
  generalize 2 ^ Nat.log2 (max (n / 32) 1) = step at *
  have up : n ≤ (n + step - 1) / step * step := by
    have := Nat.div_add_mod' (n + step - 1) step
    have := Nat.mod_lt (n + step - 1) s0
    omega
  refine cheapest_all (p := fun m => n ≤ m) (fun x hx => ?_) up
  obtain ⟨i, _, e⟩ := List.mem_map.1 hx
  omega

/-- `length_for`: the length that the products modulo `β^n − 1` have which make one of `a` limbs by `b`, by `length`'s `cost` and the `key` that its
`min_by_key` goes by, whichever they are. -/
def lengthFor (cost key : Nat → Nat) (a b : Nat) : Nat :=
  let whole := lengthF cost (a + b)
  if a < 8 * b then whole
  else
    let step := 2 ^ Nat.log2 (max b 1)
    let shorter := ((List.range 13).map fun i => 4 * step + i * step).filter fun n => 4 * b ≤ n
    (cheapest key (shorter ++ [whole])).getD whole

/-- There's room for more than `b` limbs, so that each product takes some of `a`; and for all of a square. -/
theorem lengthFor_room (cost key : Nat → Nat) {a b : Nat} (hb : 0 < b) (h : b ≤ a) : b < lengthFor cost key a b := by
  have w := lengthF_room cost (a + b)
  simp only [lengthFor]
  split
  · omega
  refine cheapest_all (p := fun m => b < m) (fun x hx => ?_) (by omega)
  rcases List.mem_append.1 hx with hx | hx
  · have := of_decide_eq_true (List.mem_filter.1 hx).2; omega
  · simp only [List.mem_singleton] at hx; omega

theorem lengthFor_square (cost key : Nat → Nat) (a : Nat) : 2 * a ≤ lengthFor cost key a a := by
  have w := lengthF_room cost (a + a)
  simp only [lengthFor]
  split
  · omega
  · omega

/-- The choices that the code makes: its limits (`mul.rs`), and where the transform takes over, whether it cuts a number at all, and into how many pieces at
the most (`fft.rs`). How long each length is reckoned to take (`cost`, and `length_for`'s `key` for each two lengths), how many pieces are taken for it
(`pick`), and which of two numbers that are alike `ptr::eq` says are one (`same`), may be anything. -/
def Choices.code (same : List Nat → List Nat → Bool) (cost pick : Nat → Nat) (key : Nat → Nat → Nat → Nat) : Choices where
  same := same
  limits :=
    { karatsuba := 24, toom3 := 130, toom3Square := 132, toom4 := 650, toom4Square := 380, toom6 := 900, toom42 := 50
      toom42Longer := 80, toom32 := 44, toom43 := 74, toom53 := 130, toom63 := 124, toom63Over42 := 300, toom63NearAThird := 200, toom54 := 148
      toom54Below := 540, rows := 4, knownFrom := 6, knownTo := 32, halves := 12
      squareFrom := 9, squareTo := 64, squareHalves := 24 }
  takes a b :=
    if b.length < 625 then false
    else if same a b then 1400 ≤ b.length
    else 1980 ≤ b.length || (5 * b.length ≤ 4 * a.length && 3950 ≤ a.length + b.length)
  pick := pick
  fermat := 224
  most := 13
  halves := 96
  len a b := lengthFor cost (key a b) a b

/-- **What the code computes for a product is the product,** for any two numbers. -/
theorem everyProduct_right {same : List Nat → List Nat → Bool} (hs : ∀ x y, same x y = true → x = y) (cost pick : Nat → Nat) (key : Nat → Nat → Nat → Nat)
    (depth : Nat) : Multiplies (2 ^ 64) (product (.code same cost pick key) depth) :=
  product_right
    { same := hs, karatsuba := by simp [Choices.code], rows := by simp [Choices.code], halves := by simp [Choices.code], squareHalves := by simp [Choices.code], fermat := by simp [Choices.code], most := by simp [Choices.code]
      room := fun x y hy h => lengthFor_room cost (key x y) hy h
      square := fun x => lengthFor_square cost (key x x) x } depth

end BigNumbers

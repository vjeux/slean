module
import all Init.Grind.Ring.CommSolver
import all Lean.Meta.Sym.Arith.Poly

/-!
# `grind`'s polynomials of a ring: blocks for chains of objects (spec 027 FR82, spec 006 FR19)

`grind`'s solver for commutative rings works on `Lean.Grind.CommRing.Mon`, a chain of powers of variables, and `Poly`, a chain of
monomials with their coefficients that ends in a constant. slean has the powers of one in a block, and the terms of the other in a block with
the constant beside it (`engines/slean-base/src/ring.rs`). Here is proved, for each operation of the solver's and for all monomials and
polynomials, that what slean's gives on the blocks of its arguments is the block of what Lean's own function gives on these: Lean's is unfolded
here, nothing is said about it. Two monomials with one block are one, and two polynomials (`powers_inj`, `block_inj`), so what follows from
the results is the same, too: which term is the leading one, what a rule leaves, and whether nothing is left.

* **For blocks in any order,** also where the solver has normal ones only: a variable twice, an exponent or a coefficient that's 0.
* **With a characteristic and without one** (`Poly.insert` and `Poly.insertC`, …): one operation for both here, on what's left of a number
  (`modulo`).
* **Without a limit.** `Mon.mul`, `Mon.revlex`, `Poly.combine` and what calls them have a number of steps in Lean that's never gone: one more
  than both sides have parts. slean's have none (`product_enough`, `merge_enough`). Their inner functions, which a program can give any number,
  put one side behind the other where it's gone, and so do slean's (`mulGo_right`, `combineGo_right`).

The solver's `simpM?` and `spolM` are in a monad, for the ring's characteristic and for what stops them. They stand here as the functions of
the characteristic that they are (`simpM?`, `spolBy`), copied line by line, and so is the normalizer's `commonPart`, which is `partial`; the
pure `Poly.spol` is Lean's own.

A variable is any number (`Nat`), and so is an exponent. The code has words where all of them fit in 32 bits, and the numbers otherwise: one
loop for both, which goes over to the numbers where the sum of two exponents doesn't fit (`with!`, `Number::plus`).

The code counts what Lean's functions allocate, too (`engines/slean-base/src/heartbeats.rs`): `int`, `nat`, `nat_abs`, `as_int` and `in_place` give
what they're given, and `cells` gives nothing, so nothing here speaks of them, nor of who holds a side of a sum (`Held`).

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `product`, `mulGo_right`, `mulPow_right` | `engines/slean-base/src/ring.rs` `product` | `b5c18e2c` |
| `product_enough`, `mul_right` | `engines/slean-base/src/ring.rs` `Mon::mul` | `ec7de605` |
| `mulGo_right` | `engines/slean-base/src/ring.rs` `Mon::mul_fuel` | `851c2464` |
| `sideBySide` | `engines/slean-base/src/ring.rs` `side_by_side` | `25bb7ccd` |
| `mul_nc_right` | `engines/slean-base/src/ring.rs` `Mon::mul_nc` | `8ae8b13e` |
| `lcm` | `engines/slean-base/src/ring.rs` `Mon::lcm` | `5791784a` |
| `div` | `engines/slean-base/src/ring.rs` `Mon::div` | `2cc0c452` |
| `divides` | `engines/slean-base/src/ring.rs` `Mon::divides` | `edf02205` |
| `shares` | `engines/slean-base/src/ring.rs` `Mon::shares_var` | `d137ed78` |
| `degree_right` | `engines/slean-base/src/ring.rs` `Mon::degree` | `af039a04` |
| `grevlex_right` | `engines/slean-base/src/ring.rs` `Mon::grevlex` | `a8084b24` |
| `revlex` | `engines/slean-base/src/ring.rs` `Mon::revlex` | `3efa18b0` |
| `degreeOf_right` | `engines/slean-base/src/ring.rs` `Mon::degree_of` | `0b3119c5` |
| `cancelVar_right` | `engines/slean-base/src/ring.rs` `Mon::cancel_var` | `e26947fb` |
| `size_right` | `engines/slean-base/src/ring.rs` `Mon::size` | `18aad14c` |
| `modulo` | `engines/slean-base/src/ring.rs` `Modulo::of` | `aeeb74bb` |
| `modulo`, of a number and one that isn't 0 or is | `engines/slean-base/src/ring.rs` `remainder` | `47b9403b` |
| `simpM?`'s `k₂' ∣ k₁'` | `engines/slean-base/src/ring.rs` `is_multiple` | `84d716f4` |
| `drops` | `engines/slean-base/src/ring.rs` `Modulo::drops` | `b378d28a` |
| `addConst` | `engines/slean-base/src/ring.rs` `Poly::add_const` | `5c73fcee` |
| `insert` | `engines/slean-base/src/ring.rs` `Poly::insert` | `d32d445b` |
| `insert` | `engines/slean-base/src/ring.rs` `Poly::insert_into` | `b8bcac24` |
| `put` | `engines/slean-base/src/ring.rs` `Poly::put` | `bd62b645` |
| `mulConst` | `engines/slean-base/src/ring.rs` `Poly::mul_const` | `ad7fa009` |
| `mulMon` | `engines/slean-base/src/ring.rs` `Poly::mul_mon` | `1d071beb` |
| `times` | `engines/slean-base/src/ring.rs` `Poly::times_all` | `dca52e23` |
| `times` | `engines/slean-base/src/ring.rs` `Poly::times` | `3d9ec011` |
| `mulMonNc` | `engines/slean-base/src/ring.rs` `Poly::mul_mon_nc` | `6bcb26e2` |
| `mulMonNcOnto` | `engines/slean-base/src/ring.rs` `Poly::mul_mon_nc_onto` | `e03bf6ff` |
| `merge`, `sum` | `engines/slean-base/src/ring.rs` `Poly::combine_fuel` | `77aee506` |
| `combine_right` | `engines/slean-base/src/ring.rs` `Poly::combine` | `d70a1fef` |
| `mulOnto` | `engines/slean-base/src/ring.rs` `Poly::mul_onto` | `859699bd` |
| `pow` | `engines/slean-base/src/ring.rs` `Poly::pow` | `4369dae9` |
| `cofactors` | `engines/slean-base/src/ring.rs` `cofactors` | `b9c10ee0` |
| `spol` | `engines/slean-base/src/ring.rs` `Poly::spol` | `73291168` |
| `simpM?`, `goes`, `hit`, `factors`, `rewrite` | `engines/slean-base/src/ring.rs` `Poly::rewrite` | `ff44c3f2` |
| `divConst_right` | `engines/slean-base/src/ring.rs` `Poly::div_const` | `4628f0ff` |
| `normEq0_right` | `engines/slean-base/src/ring.rs` `Poly::norm_eq0` | `3fafa3cb` |
| `gcds` | `engines/slean-base/src/ring.rs` `Poly::gcd_onto` | `74dce62c` |
| `gcdCoeffs` | `engines/slean-base/src/ring.rs` `Poly::gcd_coeffs` | `907babc1` |
| `maxDegreeOf_right` | `engines/slean-base/src/ring.rs` `Poly::max_degree_of` | `ad2ca411` |
| `isSorted` | `engines/slean-base/src/ring.rs` `Poly::is_sorted` | `9718779a` |
| `checkCoeffs_right` | `engines/slean-base/src/ring.rs` `Poly::check_coeffs` | `2b8edf84` |
| `checkNoUnitMon_right` | `engines/slean-base/src/ring.rs` `Poly::check_no_unit_mon` | `f9a45ded` |
| `isZero_right` | `engines/slean-base/src/ring.rs` `Poly::is_zero` | `36f0610f` |
| `lc_right` | `engines/slean-base/src/ring.rs` `Poly::leading_coefficient` | `0cb8dee6` |
| `lm_right` | `engines/slean-base/src/ring.rs` `Poly::leading_monomial` | `2ff20958` |
| `length_right_poly`, `numTerms_right` | `engines/slean-base/src/ring.rs` `Poly::length` | `eb105e7e` |
| `degree_right_poly` | `engines/slean-base/src/ring.rs` `Poly::degree` | `f5d0bb73` |
| `divides_right_poly` | `engines/slean-base/src/ring.rs` `Poly::divides` | `24e0338d` |
| `common` | `engines/slean-base/src/ring.rs` `Poly::common_part` | `409fd7ed` |
| `cancelVarOnto` | `ports/slean-init/src/tactics/init/grind/ring/comm_solver.rs` `cancel_var_onto` | `4cae2f86` |
-/

open Lean.Grind.CommRing

namespace RingPolynomials

/-! ## Monomials -/

/-- The powers of a monomial, as `slean_base::ring::Mon` has them: each a variable and its exponent, in one block. -/
def powers : Mon → List (Nat × Nat)
  | .unit => []
  | .mult p m => (p.x, p.k) :: powers m

theorem powers_inj {m n : Mon} (h : powers m = powers n) : m = n := by
  induction m generalizing n with
  | unit => cases n <;> simp_all [powers]
  | mult p m ih => cases n with
    | unit => simp [powers] at h
    | mult q n =>
      simp only [powers, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [ih h3, show p = q by cases p; cases q; simp_all]

theorem beq_right (m n : Mon) : (m == n) = (powers m == powers n) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => h ▸ rfl, powers_inj⟩

theorem size_right (m : Mon) : m.size = (powers m).length := by
  induction m <;> simp_all [Mon.size, powers]

theorem length_right (m : Mon) : m.length = (powers m).length := by
  induction m <;> simp_all [Mon.length, powers, Nat.add_comm]

theorem concat_right (m n : Mon) : powers (m.concat n) = powers m ++ powers n := by
  induction m <;> simp_all [Mon.concat, powers]

/-- `degree` -/
theorem degree_right (m : Mon) : m.degree = (powers m).foldl (fun d p => d + p.2) 0 := by
  have go (m : Mon) (d : Nat) : (powers m).foldl (fun d p => d + p.2) d = d + m.degree := by
    induction m generalizing d <;> simp_all [Mon.degree, powers, Nat.add_assoc]
  rw [go, Nat.zero_add]

/-- `product`: `out` is what's done so far, and no step more where it's as long as the fuel. -/
def product (fuel : Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | (x, k) :: a, (y, l) :: b, out =>
    if fuel ≤ out.length then out ++ ((x, k) :: a ++ (y, l) :: b)
    else if x < y then product fuel a ((y, l) :: b) (out ++ [(x, k)])
    else if y < x then product fuel ((x, k) :: a) b (out ++ [(y, l)])
    else product fuel a b (out ++ [(x, k + l)])
  | a, b, out => out ++ (a ++ b)
termination_by a b => a.length + b.length

theorem mulGo_right (n : Nat) (m₁ m₂ : Mon) (out : List (Nat × Nat)) :
    product (out.length + n) (powers m₁) (powers m₂) out = out ++ powers (Mon.mul.go n m₁ m₂) := by
  induction n generalizing m₁ m₂ out with
  | zero => cases m₁ <;> cases m₂ <;> simp [product, powers, Mon.mul.go, concat_right, Mon.concat]
  | succ n ih =>
    cases m₁ with
    | unit => cases m₂ <;> simp [product, powers, Mon.mul.go]
    | mult p m₁ => cases m₂ with
      | unit => simp [product, powers, Mon.mul.go]
      | mult q m₂ =>
        have h : ¬ out.length + (n + 1) ≤ out.length := by omega
        have e (t : Nat × Nat) : out.length + (n + 1) = (out ++ [t]).length + n := by simp; omega
        simp only [powers, product, h, ite_false, Mon.mul.go, Power.varLt, Bool.cond_eq_ite, Nat.blt_eq]
        split
        · rw [e, show (q.x, q.k) :: powers m₂ = powers (.mult q m₂) from rfl, ih]; simp [powers]
        · split
          · rw [e, show (p.x, p.k) :: powers m₁ = powers (.mult p m₁) from rfl, ih]; simp [powers]
          · rw [e, ih]; simp [powers]

/-- Where there's a step for each power, how many more there are decides nothing. -/
theorem product_enough (n n' : Nat) (a b out : List (Nat × Nat)) (h : out.length + (a.length + b.length) ≤ n)
    (h' : out.length + (a.length + b.length) ≤ n') : product n a b out = product n' a b out := by
  induction hl : a.length + b.length using Nat.strongRecOn generalizing a b out with
  | _ l ih => cases a with
    | nil => cases b <;> simp [product]
    | cons x a => cases b with
      | nil => simp [product]
      | cons y b =>
        obtain ⟨x, k⟩ := x; obtain ⟨y, l⟩ := y
        simp only [List.length_cons] at h h' hl
        have g : ¬ n ≤ out.length := by omega
        have g' : ¬ n' ≤ out.length := by omega
        rw [product, product]
        simp only [g, g', ite_false]
        rw [ih _ (by simp only [List.length_cons]; omega) a ((y, l) :: b) _ (by simp; omega) (by simp; omega) rfl,
          ih _ (by simp only [List.length_cons]; omega) ((x, k) :: a) b _ (by simp; omega) (by simp; omega) rfl,
          ih _ (by omega) a b _ (by simp; omega) (by simp; omega) rfl]

/-- `Mon::mul`, for any number of steps that's enough. -/
theorem mul_right (m₁ m₂ : Mon) (n : Nat) (h : m₁.length + m₂.length ≤ n) :
    product n (powers m₁) (powers m₂) [] = powers (m₁.mul m₂) := by
  rw [length_right, length_right] at h
  rw [product_enough n (0 + (m₁.length + m₂.length + 1)) _ _ [] (by simpa using h) (by simp [length_right])]
  simpa [Mon.mul] using mulGo_right (m₁.length + m₂.length + 1) m₁ m₂ []

/-- With fuel without end, of one power: `mulPow`. -/
theorem mulPow_right (p : Power) (m : Mon) (n : Nat) (h : (powers m).length < n) :
    product n [(p.x, p.k)] (powers m) [] = powers (m.mulPow p) := by
  have go (m : Mon) (out : List (Nat × Nat)) (h : out.length + (powers m).length < n) :
      product n [(p.x, p.k)] (powers m) out = out ++ powers (m.mulPow p) := by
    induction m generalizing out with
    | unit => simp [product, powers, Mon.mulPow]
    | mult q m ih =>
      simp only [powers, List.length_cons] at h
      have h' : ¬ n ≤ out.length := by omega
      simp only [powers, product, h', ite_false, Mon.mulPow, Power.varLt, Bool.cond_eq_ite, Nat.blt_eq]
      split
      · simp [powers]
      · split
        · rw [ih _ (by simp; omega)]; simp [powers]
        · cases h' : powers m <;> simp [powers, h']
  simpa using go m [] (by simpa using h)

/-- `side_by_side` -/
def sideBySide (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  match a.getLast?, b with
  | some (x, k), (y, l) :: b => if x = y then a.dropLast ++ [(x, k + l)] ++ b else a ++ (y, l) :: b
  | _, b => a ++ b

theorem mul_nc_right (m₁ m₂ : Mon) : powers (m₁.mul_nc m₂) = sideBySide (powers m₁) (powers m₂) := by
  induction m₁ with
  | unit => cases h : powers m₂ <;> simp [Mon.mul_nc, sideBySide, powers, h]
  | mult p m₁ ih =>
    cases m₁ with
    | unit =>
      cases m₂ with
      | unit => simp [Mon.mul_nc, Mon.mulPow_nc, sideBySide, powers]
      | mult q m₂ =>
        simp only [Mon.mul_nc, Mon.mulPow_nc, sideBySide, powers, List.getLast?_singleton, Bool.cond_eq_ite, beq_iff_eq]
        split <;> simp [powers]
    | mult q m₁ =>
      simp only [Mon.mul_nc, powers] at ih ⊢
      rw [ih]
      simp only [sideBySide, List.getLast?_cons_cons]
      cases h : powers m₂ with
      | nil => cases ((q.x, q.k) :: powers m₁).getLast? <;> simp
      | cons r b =>
        cases h' : ((q.x, q.k) :: powers m₁).getLast? with
        | none => simp
        | some r => simp only []; split <;> simp

/-- `lcm` -/
def lcm : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | (x, k) :: a, (y, l) :: b =>
    if x < y then (x, k) :: lcm a ((y, l) :: b)
    else if y < x then (y, l) :: lcm ((x, k) :: a) b
    else (if l < k then (x, k) else (y, l)) :: lcm a b
  | a, b => a ++ b
termination_by a b => a.length + b.length

theorem lcm_right (m₁ m₂ : Mon) : powers (m₁.lcm m₂) = lcm (powers m₁) (powers m₂) := by
  induction hn : (powers m₁).length + (powers m₂).length using Nat.strongRecOn generalizing m₁ m₂ with
  | _ n ih => cases m₁ with
    | unit => cases m₂ <;> simp [Mon.lcm, lcm, powers]
    | mult p m₁ => cases m₂ with
      | unit => simp [Mon.lcm, lcm, powers]
      | mult q m₂ =>
        simp only [powers, List.length_cons] at hn
        have h1 := ih _ (by omega) m₁ m₂ rfl
        have h2 := ih _ (by simp only [powers, List.length_cons]; omega) m₁ (.mult q m₂) rfl
        have h3 := ih _ (by simp only [powers, List.length_cons]; omega) (.mult p m₁) m₂ rfl
        simp only [powers] at h1 h2 h3 ⊢
        rw [Mon.lcm, lcm]
        rcases Nat.lt_trichotomy p.x q.x with h | h | h
        · simp [h, Nat.compare_eq_lt.2 h, powers, h2]
        · simp only [h, Nat.compare_eq_eq.2 rfl, powers, h1, Nat.lt_irrefl, ite_false]
          split
          · rw [Nat.max_eq_left (by omega)]
          · rw [Nat.max_eq_right (by omega)]
        · simp [h, Nat.not_lt.2 (Nat.le_of_lt h), Nat.compare_eq_gt.2 h, powers, h3]

/-- `div` -/
def div : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | (x, k) :: a, (y, l) :: b =>
    if x < y then (x, k) :: div a ((y, l) :: b)
    else if y < x then []
    else if k - l = 0 then div a b else (x, k - l) :: div a b
  | a, _ => a
termination_by a b => a.length + b.length

theorem div_right (m₁ m₂ : Mon) : powers (m₁.div m₂) = div (powers m₁) (powers m₂) := by
  induction hn : (powers m₁).length + (powers m₂).length using Nat.strongRecOn generalizing m₁ m₂ with
  | _ n ih => cases m₁ with
    | unit => cases m₂ <;> simp [Mon.div, div, powers]
    | mult p m₁ => cases m₂ with
      | unit => simp [Mon.div, div, powers]
      | mult q m₂ =>
        simp only [powers, List.length_cons] at hn
        have h1 := ih _ (by omega) m₁ m₂ rfl
        have h2 := ih _ (by simp only [powers, List.length_cons]; omega) m₁ (.mult q m₂) rfl
        simp only [powers] at h1 h2 ⊢
        rw [Mon.div, div]
        rcases Nat.lt_trichotomy p.x q.x with h | h | h
        · simp [h, Nat.compare_eq_lt.2 h, powers, h2]
        · simp only [h, Nat.compare_eq_eq.2 rfl, Nat.lt_irrefl, ite_false, beq_iff_eq]
          split <;> simp [powers, h1]
        · simp [h, Nat.not_lt.2 (Nat.le_of_lt h), Nat.compare_eq_gt.2 h, powers]

/-- `divides` -/
def divides : List (Nat × Nat) → List (Nat × Nat) → Bool
  | (x, k) :: a, (y, l) :: b =>
    if x < y then false
    else if y < x then divides ((x, k) :: a) b
    else if l < k then false else divides a b
  | a, _ => a.isEmpty
termination_by a b => a.length + b.length

theorem divides_right (m₁ m₂ : Mon) : m₁.divides m₂ = divides (powers m₁) (powers m₂) := by
  induction hn : (powers m₁).length + (powers m₂).length using Nat.strongRecOn generalizing m₁ m₂ with
  | _ n ih => cases m₁ with
    | unit => cases m₂ <;> simp [Mon.divides, divides, powers]
    | mult p m₁ => cases m₂ with
      | unit => simp [Mon.divides, divides, powers]
      | mult q m₂ =>
        simp only [powers, List.length_cons] at hn
        have h1 := ih _ (by omega) m₁ m₂ rfl
        have h2 := ih _ (by simp only [powers, List.length_cons]; omega) (.mult p m₁) m₂ rfl
        simp only [powers] at h1 h2 ⊢
        rw [Mon.divides, divides]
        rcases Nat.lt_trichotomy p.x q.x with h | h | h
        · simp [h, Nat.compare_eq_lt.2 h]
        · simp only [h, Nat.compare_eq_eq.2 rfl, Nat.lt_irrefl, ite_false, h1]
          split
          · simp [show ¬ p.k ≤ q.k by omega]
          · simp [show p.k ≤ q.k by omega]
        · simp [h, Nat.not_lt.2 (Nat.le_of_lt h), Nat.compare_eq_gt.2 h, h2]

/-- `shares_var` -/
def shares : List (Nat × Nat) → List (Nat × Nat) → Bool
  | (x, k) :: a, (y, l) :: b =>
    if x = y then true
    else if x < y then shares a ((y, l) :: b)
    else shares ((x, k) :: a) b
  | _, _ => false
termination_by a b => a.length + b.length

theorem sharesVar_right (m₁ m₂ : Mon) : m₁.sharesVar m₂ = shares (powers m₁) (powers m₂) := by
  induction hn : (powers m₁).length + (powers m₂).length using Nat.strongRecOn generalizing m₁ m₂ with
  | _ n ih => cases m₁ with
    | unit => cases m₂ <;> simp [Mon.sharesVar, shares, powers]
    | mult p m₁ => cases m₂ with
      | unit => simp [Mon.sharesVar, shares, powers]
      | mult q m₂ =>
        simp only [powers, List.length_cons] at hn
        have h2 := ih _ (by simp only [powers, List.length_cons]; omega) m₁ (.mult q m₂) rfl
        have h3 := ih _ (by simp only [powers, List.length_cons]; omega) (.mult p m₁) m₂ rfl
        simp only [powers] at h2 h3 ⊢
        rw [Mon.sharesVar, shares]
        rcases Nat.lt_trichotomy p.x q.x with h | h | h
        · simp [h, Nat.compare_eq_lt.2 h, Nat.ne_of_lt h, h2]
        · simp [h]
        · simp [Nat.not_lt.2 (Nat.le_of_lt h), Nat.compare_eq_gt.2 h, Nat.ne_of_gt h, h3]

/-- `revlex`: `last` is what the last variable said at which they differed. -/
def revlex : List (Nat × Nat) → List (Nat × Nat) → Ordering → Ordering
  | (x, k) :: a, (y, l) :: b, last =>
    if x < y then revlex a ((y, l) :: b) .lt
    else if y < x then revlex ((x, k) :: a) b .gt
    else revlex a b (if k = l then last else compare l k)
  | [], [], last => last
  | [], _, _ => .gt
  | _, _, _ => .lt
termination_by a b => a.length + b.length

theorem revlexWF_right (m₁ m₂ : Mon) (last : Ordering) :
    revlex (powers m₁) (powers m₂) last = (m₁.revlexWF m₂).then last := by
  induction hn : (powers m₁).length + (powers m₂).length using Nat.strongRecOn generalizing m₁ m₂ last with
  | _ n ih => cases m₁ with
    | unit => cases m₂ <;> simp [Mon.revlexWF, revlex, powers]
    | mult p m₁ => cases m₂ with
      | unit => simp [Mon.revlexWF, revlex, powers]
      | mult q m₂ =>
        simp only [powers, List.length_cons] at hn
        have h1 := fun l => ih _ (by omega) m₁ m₂ l rfl
        have h2 := fun l => ih _ (by simp only [powers, List.length_cons]; omega) m₁ (.mult q m₂) l rfl
        have h3 := fun l => ih _ (by simp only [powers, List.length_cons]; omega) (.mult p m₁) m₂ l rfl
        simp only [powers] at h1 h2 h3 ⊢
        rw [Mon.revlexWF, revlex]
        simp only [Bool.cond_eq_ite, beq_iff_eq, Nat.blt_eq]
        rcases Nat.lt_trichotomy p.x q.x with h | h | h
        · simp only [h, ite_true, h2, Nat.ne_of_lt h, ite_false]
          cases m₁.revlexWF (.mult q m₂) <;> rfl
        · simp only [h, Nat.lt_irrefl, ite_false, ite_true, h1, powerRevlex, Bool.cond_eq_ite, Nat.blt_eq]
          rcases Nat.lt_trichotomy p.k q.k with h' | h' | h'
          · simp only [h', ite_true, Nat.ne_of_lt h', ite_false, Nat.compare_eq_gt.2 h']
            cases m₁.revlexWF m₂ <;> rfl
          · simp only [h', Nat.lt_irrefl, ite_false, ite_true]
            cases m₁.revlexWF m₂ <;> rfl
          · simp only [h', Nat.not_lt.2 (Nat.le_of_lt h'), ite_true, Nat.ne_of_gt h', ite_false, Nat.compare_eq_lt.2 h']
            cases m₁.revlexWF m₂ <;> rfl
        · simp only [h, Nat.not_lt.2 (Nat.le_of_lt h), ite_true, h3, Nat.ne_of_gt h, ite_false]
          cases (Mon.mult p m₁).revlexWF m₂ <;> rfl

theorem revlex_right (m₁ m₂ : Mon) : m₁.revlex m₂ = revlex (powers m₁) (powers m₂) .eq := by
  have fuel (n : Nat) (m₁ m₂ : Mon) : m₁.revlexFuel n m₂ = m₁.revlexWF m₂ := by
    induction n generalizing m₁ m₂ with
    | zero => rfl
    | succ n ih => cases m₁ <;> cases m₂ <;> simp only [Mon.revlexFuel, Mon.revlexWF, ih]
  rw [revlexWF_right, Mon.revlex, fuel]; cases m₁.revlexWF m₂ <;> rfl

theorem grevlex_right (m₁ m₂ : Mon) :
    m₁.grevlex m₂ = (compare m₁.degree m₂.degree).then (revlex (powers m₁) (powers m₂) .eq) := by
  rw [Mon.grevlex, revlex_right]

theorem degreeOf_right (m : Mon) (x : Nat) : m.degreeOf x = ((powers m).find? (·.1 == x)).elim 0 (·.2) := by
  induction m with
  | unit => rfl
  | mult p m ih => by_cases h : p.x = x <;> simp [Mon.degreeOf, powers, h, ih]

theorem cancelVar_right (m : Mon) (x : Nat) : powers (m.cancelVar x) = (powers m).eraseP (·.1 == x) := by
  induction m with
  | unit => rfl
  | mult p m ih => by_cases h : p.x = x <;> simp [Mon.cancelVar, powers, h, ih]

/-! ## Polynomials -/

/-- A polynomial as `slean_base::ring::Poly` has it: its terms, each a coefficient and a monomial, and the constant beside them. -/
def block : Poly → List (Int × Mon) × Int
  | .num k => ([], k)
  | .add k m p => ((k, m) :: (block p).1, (block p).2)

theorem block_inj {p q : Poly} (h : block p = block q) : p = q := by
  induction p generalizing q with
  | num k => cases q <;> simp_all [block]
  | add k m p ih => cases q with
    | num l => simp [block] at h
    | add l n q =>
      simp only [block, Prod.mk.injEq, List.cons.injEq] at h
      rw [h.1.1.1, h.1.1.2, ih (Prod.ext h.1.2 h.2)]

theorem beq_right_poly (p q : Poly) : (p == q) = (block p == block q) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => h ▸ rfl, block_inj⟩

/-- `Modulo::of`: `k % c`, or `k` where there's no `c`. -/
def modulo : Option Nat → Int → Int
  | some c, k => k % c
  | none, k => k

/-- Lean's function without a characteristic, or the one with it. -/
def either {α : Sort _} (c : Option Nat) (none' : α) (some' : Nat → α) : α := match c with | none => none' | some c => some' c

theorem addConst_sum (c : Option Nat) (p : Poly) (k : Int) :
    block (either c (p.addConst k) (p.addConstC k)) = ((block p).1, modulo c ((block p).2 + k)) := by
  cases c with
  | none =>
    have go (p : Poly) : block (Poly.addConst.go k p) = ((block p).1, (block p).2 + k) := by
      induction p <;> simp_all [Poly.addConst.go, block]
    by_cases h : k = 0 <;> simp [either, Poly.addConst, modulo, h, go]
  | some c => induction p <;> simp_all [either, Poly.addConstC, block, modulo]

/-- `Poly::add_const`: `p` itself where there's nothing to add. -/
def addConst (c : Option Nat) (k : Int) (p : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  if c.isNone && k == 0 then p else (p.1, modulo c (p.2 + k))

theorem addConst_right (c : Option Nat) (p : Poly) (k : Int) :
    block (either c (p.addConst k) (p.addConstC k)) = addConst c k (block p) := by
  rw [addConst_sum, addConst]
  split
  · next h => rw [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h; rw [h.1, h.2, modulo, Int.add_zero]
  · rfl

/-- `Poly::put`: in front of the first one that's no larger, and added to that if it has the same monomial. -/
def put (c : Option Nat) (k : Int) (m : Mon) : List (Int × Mon) → List (Int × Mon)
  | [] => [(k, m)]
  | (l, n) :: a => match m.grevlex n with
    | .lt => (l, n) :: put c k m a
    | .gt => (k, m) :: (l, n) :: a
    | .eq => if modulo c (k + l) = 0 then a else (modulo c (k + l), m) :: a

theorem put_right (c : Option Nat) (k : Int) (m : Mon) (p : Poly) :
    block (either c (Poly.insert.go k m p) (fun c => Poly.insertC.go m c k p)) = (put c k m (block p).1, (block p).2) := by
  cases c <;> simp only [either] <;> induction p <;>
    simp_all only [Poly.insert.go, Poly.insertC.go, block, put, modulo, Bool.cond_eq_ite, beq_iff_eq] <;>
    split <;> (try split) <;> simp_all [block]

/-- `Poly::insert` -/
def insert (c : Option Nat) (k : Int) (m : Mon) (p : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  let k := modulo c k
  if k = 0 then p
  else if c.isNone && m == .unit then (p.1, p.2 + k)
  else (put c k m p.1, p.2)

theorem insert_right (c : Option Nat) (k : Int) (m : Mon) (p : Poly) :
    block (either c (p.insert k m) (p.insertC k m)) = insert c k m (block p) := by
  cases c with
  | none =>
    simp only [either, Poly.insert, insert, modulo, Bool.cond_eq_ite, beq_iff_eq, Option.isNone_none, Bool.true_and]
    by_cases h : k = 0
    · simp [h]
    · by_cases h' : m = .unit
      · simp only [h, h', beq_self_eq_true, ite_true, ite_false]; exact addConst_sum none p k
      · simp only [h, beq_eq_false_iff_ne.2 h', Bool.false_eq_true, ite_false]; exact put_right none k m p
  | some c =>
    simp only [either, Poly.insertC, insert, modulo, Bool.cond_eq_ite, beq_iff_eq, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true, ite_false]
    by_cases h : k % (c : Int) = 0
    · simp [h]
    · simp only [h, ite_false]; exact put_right (some c) _ m p

theorem concat_right_poly (p q : Poly) : block (p.concat q) = ((block p).1 ++ (block q).1, (block q).2 + (block p).2) := by
  induction p with
  | num k => simpa [either, modulo, Poly.concat, block] using addConst_sum none q k
  | add k m p ih => simp [Poly.concat, block, ih]

/-- Whether a term with this coefficient goes: with a characteristic one that's 0. -/
def drops (c : Option Nat) (k : Int) : Bool := c.isSome && k == 0

/-- `Poly::times`: each coefficient times `k`, `f` of each monomial, and the constant a term with `last`, if there's one. -/
def times (c : Option Nat) (k : Int) (f : Mon → Mon) (last : Option Mon) (p : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  let a := (p.1.map fun t => (modulo c (k * t.1), f t.2)).filter fun t => !drops c t.1
  let d := modulo c (k * p.2)
  match last with
  | some m => if p.2 ≠ 0 ∧ drops c d = false then (a ++ [(d, m)], 0) else (a, d)
  | none => (a, d)

/-- `Poly::mul_const`: by `k` as it came, whatever is left of it. -/
def mulConst (c : Option Nat) (k : Int) (p : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  if modulo c k = 0 then ([], modulo c k) else if modulo c k = 1 then p else times c k id none p

theorem mulConst_right (c : Option Nat) (k : Int) (p : Poly) :
    block (either c (p.mulConst k) (p.mulConstC k)) = mulConst c k (block p) := by
  cases c with
  | none =>
    have go (p : Poly) : block (Poly.mulConst.go k p) = times none k id none (block p) := by
      induction p <;> simp_all [Poly.mulConst.go, block, times, modulo, drops]
    simp only [either, Poly.mulConst, mulConst, modulo, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : k = 0
    · simp [h, block]
    · by_cases h' : k = 1
      · simp [h']
      · simp only [h, h', ite_false]; exact go p
  | some c =>
    have go (k : Int) (p : Poly) : block (Poly.mulConstC.go k c p) = times (some c) k id none (block p) := by
      induction p with
      | num l => simp [Poly.mulConstC.go, block, times, modulo]
      | add l m p ih =>
        simp only [Poly.mulConstC.go, block, times, modulo, drops, Option.isSome_some, Bool.true_and, Bool.cond_eq_ite,
          beq_iff_eq, List.map_cons, List.filter_cons, id_eq] at ih ⊢
        by_cases h : k * l % c = 0 <;> simp [h, ih, block]
    simp only [either, Poly.mulConstC, mulConst, modulo, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : k % (c : Int) = 0
    · simp [h, block]
    · by_cases h' : k % (c : Int) = 1
      · simp [h']
      · simp only [h, h', ite_false]; exact go k p

/-- `Poly::mul_mon` -/
def mulMon (c : Option Nat) (k : Int) (m : Mon) (p : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  if modulo c k = 0 then ([], modulo c k) else if m == .unit then mulConst c (modulo c k) p else times c k m.mul (some m) p

theorem mulMon_right (c : Option Nat) (k : Int) (m : Mon) (p : Poly) :
    block (either c (p.mulMon k m) (p.mulMonC k m)) = mulMon c k m (block p) := by
  cases c with
  | none =>
    have go (p : Poly) : block (Poly.mulMon.go k m p) = times none k m.mul (some m) (block p) := by
      induction p with
      | num l => by_cases h : l = 0 <;> simp [Poly.mulMon.go, block, times, modulo, drops, h]
      | add l n p ih =>
        simp only [Poly.mulMon.go, block, ih, times, modulo, drops]
        by_cases h : (block p).2 = 0 <;> simp [h]
    simp only [either, Poly.mulMon, mulMon, modulo, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : k = 0
    · simp [h, block]
    · by_cases h' : (m == .unit) = true
      · simp only [h, h', ite_true, ite_false]; exact mulConst_right none k p
      · simp only [h, h', Bool.false_eq_true, ite_false]; exact go p
  | some c =>
    have go (k : Int) (p : Poly) : block (Poly.mulMonC.go k m c p) = times (some c) k m.mul (some m) (block p) := by
      induction p with
      | num l =>
        by_cases h : l = 0
        · simp [Poly.mulMonC.go, block, times, modulo, drops, h]
        · by_cases h' : k * l % c = 0 <;> simp [Poly.mulMonC.go, block, times, modulo, drops, h, h']
      | add l n p ih =>
        simp only [Poly.mulMonC.go, block, times, modulo, drops, Option.isSome_some, Bool.true_and, Bool.cond_eq_ite,
          beq_iff_eq, List.map_cons, List.filter_cons] at ih ⊢
        by_cases h : k * l % c = 0
        · simp [h, ih]
        · simp only [h, ite_false, block, ih]
          by_cases h' : (block p).2 = 0 <;> by_cases h'' : k * (block p).2 % c = 0 <;> simp [h, h', h'']
    simp only [either, Poly.mulMonC, mulMon, modulo, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : k % (c : Int) = 0
    · simp [h, block]
    · by_cases h' : (m == .unit) = true
      · simp only [h, h', ite_true, ite_false]; exact mulConst_right (some c) _ p
      · simp only [h, h', Bool.false_eq_true, ite_false]; exact go k p

/-- `Poly::mul_mon_nc_onto`: each product put in at its place, and the constant's. -/
def mulMonNcOnto (c : Option Nat) (k : Int) (m : Mon) (p acc : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  insert none (modulo c (k * p.2)) m (p.1.foldl (fun acc t => insert none (modulo c (k * t.1)) (m.mul_nc t.2) acc) acc)

/-- `Poly::mul_mon_nc` -/
def mulMonNc (c : Option Nat) (k : Int) (m : Mon) (p : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  if modulo c k = 0 then ([], modulo c k) else if m == .unit then mulConst c (modulo c k) p else mulMonNcOnto c k m p ([], 0)

theorem mulMonNcGo_right (c : Option Nat) (k : Int) (m : Mon) (p acc : Poly) :
    block (either c (Poly.mulMon_nc.go k m p acc) (fun c => Poly.mulMonC_nc.go k m c p acc)) =
      mulMonNcOnto c k m (block p) (block acc) := by
  have one (k : Int) (m : Mon) (p : Poly) : block (p.insert k m) = insert none k m (block p) := insert_right none k m p
  cases c <;> simp only [either] <;> induction p generalizing acc <;>
    simp_all [Poly.mulMon_nc.go, Poly.mulMonC_nc.go, block, mulMonNcOnto, modulo]

theorem mulMon_nc_right (c : Option Nat) (k : Int) (m : Mon) (p : Poly) :
    block (either c (p.mulMon_nc k m) (p.mulMonC_nc k m)) = mulMonNc c k m (block p) := by
  cases c with
  | none =>
    simp only [either, Poly.mulMon_nc, mulMonNc, modulo, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : k = 0
    · simp [h, block]
    · by_cases h' : (m == .unit) = true
      · simp only [h, h', ite_true, ite_false]; exact mulConst_right none k p
      · simp only [h, h', Bool.false_eq_true, ite_false]; exact mulMonNcGo_right none k m p (.num 0)
  | some c =>
    simp only [either, Poly.mulMonC_nc, mulMonNc, modulo, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : k % (c : Int) = 0
    · simp [h, block]
    · by_cases h' : (m == .unit) = true
      · simp only [h, h', ite_true, ite_false]; exact mulConst_right (some c) _ p
      · simp only [h, h', Bool.false_eq_true, ite_false]; exact mulMonNcGo_right (some c) k m p (.num 0)

/-- `Poly::combine_fuel`: the terms so far in `out`, `steps` of them taken; no step more where these are the fuel and there's no
characteristic. -/
def merge (c : Option Nat) (fuel : Option Nat) (steps : Nat) : List (Int × Mon) → List (Int × Mon) → List (Int × Mon)
  | (k, m) :: a, (l, n) :: b =>
    if c.isNone && fuel.any (· ≤ steps) then (k, m) :: a ++ (l, n) :: b
    else match m.grevlex n with
      | .gt => (k, m) :: merge c fuel (steps + 1) a ((l, n) :: b)
      | .lt => (l, n) :: merge c fuel (steps + 1) ((k, m) :: a) b
      | .eq =>
        if modulo c (k + l) = 0 then merge c fuel (steps + 1) a b
        else (modulo c (k + l), m) :: merge c fuel (steps + 1) a b
  | a, b => a ++ b
termination_by a b => a.length + b.length

theorem combineGo_right (n steps : Nat) (p q : Poly) :
    block (Poly.combine.go n p q) = (merge none (some (steps + n)) steps (block p).1 (block q).1, (block p).2 + (block q).2) := by
  induction n generalizing p q steps with
  | zero =>
    rw [Poly.combine.go, concat_right_poly, Int.add_comm]
    cases h : (block p).1 <;> cases h' : (block q).1 <;> rw [merge] <;> simp
  | succ n ih =>
    cases p with
    | num k => cases q with
      | num l => simp [Poly.combine.go, block, merge]
      | add l m q =>
        have := addConst_sum none (.add l m q) k
        simp only [either, modulo] at this
        simp [Poly.combine.go, this, block, merge, Int.add_comm]
    | add k m p => cases q with
      | num l =>
        have := addConst_sum none (.add k m p) l
        simp only [either, modulo] at this
        simp [Poly.combine.go, this, block, merge]
      | add l m' q =>
        have e : steps + (n + 1) = steps + 1 + n := by omega
        have h : ¬ steps + 1 + n ≤ steps := by omega
        rw [e]
        simp only [Poly.combine.go, block, merge, Option.isNone_none, Bool.true_and, Option.any_some, decide_eq_true_eq, h,
          ite_false, modulo]
        cases m.grevlex m' <;> simp only [Bool.cond_eq_ite, beq_iff_eq, block, ih (steps + 1)]
        by_cases h' : k + l = 0 <;> simp only [h', ite_true, ite_false, block, ih (steps + 1)]

theorem combineC_right (c : Nat) (fuel : Option Nat) (steps : Nat) (p q : Poly) :
    block (p.combineC q c) = (merge (some c) fuel steps (block p).1 (block q).1, modulo (some c) ((block p).2 + (block q).2)) := by
  induction hn : (block p).1.length + (block q).1.length using Nat.strongRecOn generalizing p q steps with
  | _ n ih =>
    cases p with
    | num k => cases q with
      | num l => simp [Poly.combineC, block, merge, modulo]
      | add l m q =>
        have := addConst_sum (some c) (.add l m q) k
        simp only [either] at this
        rw [Poly.combineC, this]; simp [block, merge, Int.add_comm]
    | add k m p => cases q with
      | num l =>
        have := addConst_sum (some c) (.add k m p) l
        simp only [either] at this
        rw [Poly.combineC, this]; simp [block, merge]
      | add l m' q =>
        simp only [block, List.length_cons] at hn
        have h1 := ih _ (by omega) (steps + 1) p q rfl
        have h2 := ih _ (by simp only [block, List.length_cons]; omega) (steps + 1) p (.add l m' q) rfl
        have h3 := ih _ (by simp only [block, List.length_cons]; omega) (steps + 1) (.add k m p) q rfl
        rw [Poly.combineC]
        simp only [block, merge, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at h1 h2 h3 ⊢
        cases m.grevlex m' <;> simp only [Bool.cond_eq_ite, beq_iff_eq, block, h2, h3]
        by_cases h' : (k + l) % (c : Int) = 0 <;> simp [h', block, h1, modulo]

/-- `Poly::combine`: `Poly::combine_fuel` with fuel without end. -/
def sum (c : Option Nat) (p q : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  (merge c none 0 p.1 q.1, modulo c (p.2 + q.2))

/-- Where there's a step for each term, the fuel and the steps so far decide nothing. -/
theorem merge_enough (c fuel : Option Nat) (steps : Nat) (a b : List (Int × Mon))
    (h : c.isSome ∨ ∀ f, fuel = some f → steps + (a.length + b.length) ≤ f) : merge c fuel steps a b = merge c none 0 a b := by
  have go (c fuel fuel' : Option Nat) (a b : List (Int × Mon)) (s t : Nat)
      (h : c.isSome ∨ ∀ f, fuel = some f → s + (a.length + b.length) ≤ f)
      (h' : c.isSome ∨ ∀ f, fuel' = some f → t + (a.length + b.length) ≤ f) : merge c fuel s a b = merge c fuel' t a b := by
    induction hn : a.length + b.length using Nat.strongRecOn generalizing a b s t with
    | _ n ih => cases a with
      | nil => cases b <;> simp [merge]
      | cons x a => cases b with
        | nil => simp [merge]
        | cons y b =>
          obtain ⟨k, m⟩ := x; obtain ⟨l, n'⟩ := y
          have g (fuel : Option Nat) (s : Nat) (h : c.isSome ∨ ∀ f, fuel = some f → s + (((k, m) :: a).length + ((l, n') :: b).length) ≤ f) :
              (c.isNone && fuel.any (· ≤ s)) = false := by
            rcases h with h | h
            · cases c <;> simp_all
            · cases fuel with
              | none => simp
              | some f => have := h f rfl; simp only [List.length_cons] at this; simp; omega
          simp only [List.length_cons] at hn
          have next (fuel : Option Nat) (s : Nat) (h : c.isSome ∨ ∀ f, fuel = some f → s + (((k, m) :: a).length + ((l, n') :: b).length) ≤ f)
              (r : Nat) (hr : r < n) : c.isSome ∨ ∀ f, fuel = some f → s + 1 + r ≤ f := by
            rcases h with h | h
            · exact .inl h
            · exact .inr fun f hf => by have := h f hf; simp only [List.length_cons] at this; omega
          rw [merge, merge]
          simp only [g fuel s h, g fuel' t h', Bool.false_eq_true, ite_false]
          rw [ih _ (by omega) a b (s + 1) (t + 1) (next fuel s h _ (by omega)) (next fuel' t h' _ (by omega)) rfl,
            ih _ (by simp only [List.length_cons]; omega) a ((l, n') :: b) (s + 1) (t + 1)
              (next fuel s h _ (by simp only [List.length_cons]; omega)) (next fuel' t h' _ (by simp only [List.length_cons]; omega)) rfl,
            ih _ (by simp only [List.length_cons]; omega) ((k, m) :: a) b (s + 1) (t + 1)
              (next fuel s h _ (by simp only [List.length_cons]; omega)) (next fuel' t h' _ (by simp only [List.length_cons]; omega)) rfl]
  exact go c fuel none a b steps 0 h (.inr fun f hf => by simp at hf)

/-- What `SafePoly.combine` gives (`src/Lean/Meta/Sym/Arith/SafePoly.lean`), which the solver calls: the steps of `combineC`, or those of
`combine` as many as it takes. -/
def combineM (c : Option Nat) (p q : Poly) : Poly :=
  either c (Poly.combine.go ((block p).1.length + (block q).1.length) p q) (p.combineC q)

/-- `Poly::length` -/
theorem length_right_poly (p : Poly) : p.length = (block p).1.length := by
  induction p <;> simp_all [Poly.length, block, Nat.add_comm]

/-- `Poly.combine` and `Poly.combineC` -/
theorem combine_right (c : Option Nat) (p q : Poly) :
    block (either c (p.combine q) (p.combineC q)) = sum c (block p) (block q) := by
  cases c with
  | none =>
    simp only [either, sum, modulo, Poly.combine]
    rw [combineGo_right _ 0, merge_enough]
    exact .inr fun f hf => by simp only [Option.some.injEq, length_right_poly] at hf; omega
  | some c =>
    simp only [either, sum]
    rw [combineC_right c none 0]

theorem combineM_right (c : Option Nat) (p q : Poly) : block (combineM c p q) = sum c (block p) (block q) := by
  cases c with
  | none =>
    simp only [combineM, either, sum, modulo]
    rw [combineGo_right _ 0, merge_enough]
    exact .inr fun f hf => by simp at hf; omega
  | some c =>
    simp only [combineM, either, sum]
    rw [combineC_right c none 0]

/-- `Poly::mul_onto`: each term of `p`, one after the other, times `q`, added to `acc`; `comm`: whether the product is commutative. -/
def mulOnto (comm : Bool) (c : Option Nat) (p q acc : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  let one := fun t : Int × Mon => if comm then mulMon c t.1 t.2 q else mulMonNc c t.1 t.2 q
  sum c (p.1.foldl (fun acc t => sum c acc (one t)) acc) (mulConst c p.2 q)

theorem mulGo_right_poly (c : Option Nat) (p q acc : Poly) :
    block (either c (Poly.mul.go q p acc) (fun c => Poly.mulC.go q c p acc)) = mulOnto true c (block p) (block q) (block acc) := by
  cases c with
  | none =>
    simp only [either]
    induction p generalizing acc with
    | num k =>
      have h1 := combine_right none acc (q.mulConst k)
      have h2 := mulConst_right none k q
      simp only [either] at h1 h2
      rw [Poly.mul.go, h1, h2]; simp [mulOnto, block]
    | add k m p ih =>
      have h1 := combine_right none acc (q.mulMon k m)
      have h2 := mulMon_right none k m q
      simp only [either] at h1 h2
      rw [Poly.mul.go, ih, h1, h2]; simp [mulOnto, block]
  | some c =>
    simp only [either]
    induction p generalizing acc with
    | num k =>
      have h1 := combine_right (some c) acc (q.mulConstC k c)
      have h2 := mulConst_right (some c) k q
      simp only [either] at h1 h2
      rw [Poly.mulC.go, h1, h2]; simp [mulOnto, block]
    | add k m p ih =>
      have h1 := combine_right (some c) acc (q.mulMonC k m c)
      have h2 := mulMon_right (some c) k m q
      simp only [either] at h1 h2
      rw [Poly.mulC.go, ih, h1, h2]; simp [mulOnto, block]

theorem mulGo_nc_right_poly (c : Option Nat) (p q acc : Poly) :
    block (either c (Poly.mul_nc.go q p acc) (fun c => Poly.mulC_nc.go q c p acc)) = mulOnto false c (block p) (block q) (block acc) := by
  cases c with
  | none =>
    simp only [either]
    induction p generalizing acc with
    | num k =>
      have h1 := combine_right none acc (q.mulConst k)
      have h2 := mulConst_right none k q
      simp only [either] at h1 h2
      rw [Poly.mul_nc.go, h1, h2]; simp [mulOnto, block]
    | add k m p ih =>
      have h1 := combine_right none acc (q.mulMon_nc k m)
      have h2 := mulMon_nc_right none k m q
      simp only [either] at h1 h2
      rw [Poly.mul_nc.go, ih, h1, h2]; simp [mulOnto, block]
  | some c =>
    simp only [either]
    induction p generalizing acc with
    | num k =>
      have h1 := combine_right (some c) acc (q.mulConstC k c)
      have h2 := mulConst_right (some c) k q
      simp only [either] at h1 h2
      rw [Poly.mulC_nc.go, h1, h2]; simp [mulOnto, block]
    | add k m p ih =>
      have h1 := combine_right (some c) acc (q.mulMonC_nc k m c)
      have h2 := mulMon_nc_right (some c) k m q
      simp only [either] at h1 h2
      rw [Poly.mulC_nc.go, ih, h1, h2]; simp [mulOnto, block]

theorem mul_right_poly (c : Option Nat) (p q : Poly) :
    block (either c (p.mul q) (p.mulC q)) = mulOnto true c (block p) (block q) ([], 0) := by
  cases c with
  | none => exact mulGo_right_poly none p q (.num 0)
  | some c => exact mulGo_right_poly (some c) p q (.num 0)

theorem mul_nc_right_poly (c : Option Nat) (p q : Poly) :
    block (either c (p.mul_nc q) (p.mulC_nc q)) = mulOnto false c (block p) (block q) ([], 0) := by
  cases c with
  | none => exact mulGo_nc_right_poly none p q (.num 0)
  | some c => exact mulGo_nc_right_poly (some c) p q (.num 0)

/-- `Poly::pow`: `p * (p * …)`, or `(… * p) * p`. -/
def pow (comm : Bool) (c : Option Nat) (p : List (Int × Mon) × Int) : Nat → List (Int × Mon) × Int
  | 0 => ([], 1)
  | n + 1 => Nat.repeat (fun acc => if comm then mulOnto comm c p acc ([], 0) else mulOnto comm c acc p ([], 0)) n p

theorem pow_right (c : Option Nat) (p : Poly) (n : Nat) : block (either c (p.pow n) (p.powC n)) = pow true c (block p) n := by
  match n with
  | 0 => cases c <;> rfl
  | 1 => cases c <;> rfl
  | n + 2 =>
    have ih := pow_right c p (n + 1)
    cases c <;> simp only [either] at ih ⊢
    · have h := mul_right_poly none p (p.pow (n + 1))
      simp only [either] at h
      rw [Poly.pow, h, ih]
      · simp [pow, Nat.repeat]
      · omega
    · rename_i c
      have h := mul_right_poly (some c) p (p.powC (n + 1) c)
      simp only [either] at h
      rw [Poly.powC, h, ih]
      · simp [pow, Nat.repeat]
      · omega

theorem pow_nc_right (c : Option Nat) (p : Poly) (n : Nat) : block (either c (p.pow_nc n) (p.powC_nc n)) = pow false c (block p) n := by
  match n with
  | 0 => cases c <;> rfl
  | 1 => cases c <;> rfl
  | n + 2 =>
    have ih := pow_nc_right c p (n + 1)
    cases c <;> simp only [either] at ih ⊢
    · have h := mul_nc_right_poly none (p.pow_nc (n + 1)) p
      simp only [either] at h
      rw [Poly.pow_nc, h, ih]
      · simp [pow, Nat.repeat]
      · omega
    · rename_i c
      have h := mul_nc_right_poly (some c) (p.powC_nc (n + 1) c) p
      simp only [either] at h
      rw [Poly.powC_nc, h, ih]
      · simp [pow, Nat.repeat]
      · omega

/-- `Poly::div_const` -/
theorem divConst_right (p : Poly) (a : Int) :
    block (p.divConst a) = ((block p).1.map (fun t => (t.1 / a, t.2)), (block p).2 / a) := by
  induction p <;> simp_all [Poly.divConst, block]

/-- `Poly::norm_eq0` -/
theorem normEq0_right (p : Poly) (c : Nat) :
    block (p.normEq0 c) = ((block p).1.filter (fun t => t.1 % (c : Int) != 0), if (block p).2 % (c : Int) != 0 then (block p).2 else 0) := by
  induction p with
  | num k => by_cases h : k % (c : Int) = 0 <;> simp [Poly.normEq0, block, h]
  | add k m p ih => by_cases h : k % (c : Int) = 0 <;> simp [Poly.normEq0, block, h, ih]

/-- `Poly::gcd_onto`: `g` with each number that's left, until it's 1. -/
def gcds (g : Nat) : List Int → Nat
  | [] => g
  | k :: a => if g = 1 then g else gcds (Nat.gcd g k.natAbs) a

/-- `Poly::gcd_coeffs`: from the first of the coefficients and the constant on. -/
def gcdCoeffs (p : List (Int × Mon) × Int) : Nat := match p.1.map (·.1) ++ [p.2] with
  | [] => 0
  | k :: a => gcds k.natAbs a

theorem gcdCoeffsGo_right (p : Poly) (g : Nat) : Poly.gcdCoeffs.go p g = gcds g ((block p).1.map (·.1) ++ [(block p).2]) := by
  induction p generalizing g with
  | num k => by_cases h : g = 1 <;> simp [Poly.gcdCoeffs.go, block, gcds, h]
  | add k m p ih => by_cases h : g = 1 <;> simp [Poly.gcdCoeffs.go, block, gcds, h, ih]

theorem gcdCoeffs_right (p : Poly) : p.gcdCoeffs = gcdCoeffs (block p) := by
  cases p with
  | num k => simp [Poly.gcdCoeffs, gcdCoeffs, block, gcds]
  | add k m p => simp [Poly.gcdCoeffs, gcdCoeffs, block, gcdCoeffsGo_right]

/-- `Poly::max_degree_of` -/
theorem maxDegreeOf_right (p : Poly) (x : Nat) :
    p.maxDegreeOf x = (block p).1.foldl (fun d t => Nat.max d (t.2.degreeOf x)) 0 := by
  have go (p : Poly) (d : Nat) : Poly.maxDegreeOf.go x p d = (block p).1.foldl (fun d t => Nat.max d (t.2.degreeOf x)) d := by
    induction p generalizing d <;> simp_all [Poly.maxDegreeOf.go, block]
  exact go p 0

/-- `Poly::is_sorted`: of each term and the next one. -/
def isSorted : List (Int × Mon) → Bool
  | t :: u :: a => t.2.grevlex u.2 == .gt && isSorted (u :: a)
  | _ => true

theorem isSorted_right (p : Poly) : p.isSorted = isSorted (block p).1 := by
  induction p with
  | num => rfl
  | add k m p ih => cases p <;> simp_all [Poly.isSorted, isSorted, block]

/-- `Poly::check_coeffs` -/
theorem checkCoeffs_right (p : Poly) : p.checkCoeffs = (block p).1.all (·.1 != 0) := by
  induction p <;> simp_all [Poly.checkCoeffs, block]

/-- `Poly::check_no_unit_mon` -/
theorem checkNoUnitMon_right (p : Poly) : p.checkNoUnitMon = (block p).1.all (·.2 != .unit) := by
  induction p with
  | num => rfl
  | add k m p ih => cases m <;> simp_all [Poly.checkNoUnitMon, block]

/-- `Poly::constant` -/
theorem getConst_right (p : Poly) : p.getConst = (block p).2 := by
  induction p <;> simp_all [Poly.getConst, block]

/-- `Poly::is_zero` -/
theorem isZero_right (p : Poly) : p.isZero = ((block p).1.isEmpty && (block p).2 == 0) := by
  cases p with
  | num k => by_cases h : k = 0 <;> simp [Poly.isZero, block, h]
  | add => simp [Poly.isZero, block]

/-- `Poly::leading_coefficient` -/
theorem lc_right (p : Poly) : p.lc = ((block p).1.head?.map (·.1)).getD (block p).2 := by cases p <;> rfl

/-- `Poly::leading_monomial` -/
theorem lm_right (p : Poly) : p.lm = ((block p).1.head?.map (·.2)).getD .unit := by cases p <;> rfl

theorem numTerms_right (p : Poly) : p.numTerms = (block p).1.length := by
  have go (p : Poly) (n : Nat) : Poly.numTerms.go p n = n + (block p).1.length := by
    induction p generalizing n <;> simp_all [Poly.numTerms.go, block]; omega
  simpa [Poly.numTerms] using go p 0

/-- `Poly::degree` -/
theorem degree_right_poly (p : Poly) : p.degree = ((block p).1.head?.map (·.2.degree)).getD 0 := by cases p <;> rfl

/-- `Poly::divides` -/
theorem divides_right_poly (p : Poly) (m : Mon) : p.divides m = ((block p).1.head?.map (·.2.divides m)).getD true := by
  cases p <;> rfl

/-! ## The rules of the solver -/

/-- `cofactors`: `k₁/g` and `-k₂/g`, `g` the greatest common divisor of both. -/
def cofactors (k₁ k₂ : Int) : Int × Int :=
  let g : Int := (Nat.gcd k₁.natAbs k₂.natAbs : Nat)
  (k₁ / g, -k₂ / g)

/-- `Poly::spol`, of two that have a leading term: the sum, by `add`, and the two factors. -/
def spol (c : Option Nat) (add : List (Int × Mon) × Int → List (Int × Mon) × Int → List (Int × Mon) × Int)
    (p q : List (Int × Mon) × Int) : Option ((List (Int × Mon) × Int) × (Int × Mon) × (Int × Mon)) :=
  match p.1, q.1 with
  | (k₁, m₁) :: a, (k₂, m₂) :: b =>
    let m := m₁.lcm m₂
    let (c₁, c₂) := cofactors k₂ k₁
    some (add (mulMon c c₁ (m.div m₁) (a, p.2)) (mulMon c c₂ (m.div m₂) (b, q.2)), (c₁, m.div m₁), (c₂, m.div m₂))
  | _, _ => none

/-- `Poly.spol`, and `Poly.spolM` with `combineM` for `combine'`. -/
def spolBy (c : Option Nat) (add : Poly → Poly → Poly) (p₁ p₂ : Poly) : SPolResult :=
  match p₁, p₂ with
  | .add k₁ m₁ p₁, .add k₂ m₂ p₂ =>
    let m    := m₁.lcm m₂
    let m₁   := m.div m₁
    let m₂   := m.div m₂
    let g    := Nat.gcd k₁.natAbs k₂.natAbs
    let c₁   := k₂/g
    let c₂   := -k₁/g
    let p₁   := p₁.mulMon' c₁ m₁ c
    let p₂   := p₂.mulMon' c₂ m₂ c
    let spol := add p₁ p₂
    { spol, m₁, m₂, k₁ := c₁, k₂ := c₂ }
  | _, _ => {}

theorem spol_is (c : Option Nat) (p q : Poly) : p.spol q c = spolBy c (·.combine' · c) p q := by
  cases p <;> cases q <;> rfl

theorem mulMon'_right (c : Option Nat) (k : Int) (m : Mon) (p : Poly) : block (p.mulMon' k m c) = mulMon c k m (block p) := by
  rw [← mulMon_right]; cases c <;> rfl

theorem mulConst'_right (c : Option Nat) (k : Int) (p : Poly) : block (p.mulConst' k c) = mulConst c k (block p) := by
  rw [← mulConst_right]; cases c <;> rfl

theorem combine'_right (c : Option Nat) (p q : Poly) : block (p.combine' q c) = sum c (block p) (block q) := by
  rw [← combine_right]; cases c <;> rfl

theorem spolBy_right (c : Option Nat) (add : Poly → Poly → Poly) (add' : List (Int × Mon) × Int → List (Int × Mon) × Int → List (Int × Mon) × Int)
    (h : ∀ p q, block (add p q) = add' (block p) (block q)) (p q : Poly) :
    let r := spolBy c add p q
    match spol c add' (block p) (block q) with
    | some (s, t₁, t₂) => block r.spol = s ∧ (r.k₁, r.m₁) = t₁ ∧ (r.k₂, r.m₂) = t₂
    | none => r = {} := by
  cases p with
  | num => simp [spolBy, spol, block]
  | add k₁ m₁ p => cases q with
    | num => simp [spolBy, spol, block]
    | add k₂ m₂ q => simp only [spolBy, spol, block, cofactors, Nat.gcd_comm k₂.natAbs, and_self, h, mulMon'_right]

theorem spol_right (c : Option Nat) (p q : Poly) :
    let r := p.spol q c
    match spol c (sum c) (block p) (block q) with
    | some (s, t₁, t₂) => block r.spol = s ∧ (r.k₁, r.m₁) = t₁ ∧ (r.k₂, r.m₂) = t₂
    | none => r = {} := by
  rw [spol_is]; exact spolBy_right c _ _ (combine'_right c) p q

/-- `spolM` -/
theorem spolM_right (c : Option Nat) (p q : Poly) :
    let r := spolBy c (combineM c) p q
    match spol c (sum c) (block p) (block q) with
    | some (s, t₁, t₂) => block r.spol = s ∧ (r.k₁, r.m₁) = t₁ ∧ (r.k₂, r.m₂) = t₂
    | none => r = {} := spolBy_right c _ _ (combineM_right c) p q

/-- `Poly.simpM?` (`src/Lean/Meta/Tactic/Grind/Arith/CommRing/SafePoly.lean`), read as a function of the ring's characteristic, and of
whether it asks for a coefficient that `k₂` divides (`checkCoeff`): `p`, `k₁`, `k₂`, `m₂`. (There it's in a monad, for the limits and the
characteristic: its `mulMonM` and `mulConstM` are `mulMon'` and `mulConst'` there.) Where `k₂` divides no coefficient but one is larger, the
remainder is left of that one. -/
def simpM? (c : Option Nat) (whole : Bool) (k₂' : Int) (m₂ : Mon) (p₂ : Poly) : Poly → Option (Poly × Int × Int × Mon)
  | .add k₁' m₁ p₁ =>
    if m₂.divides m₁ && (!whole || k₂' ∣ k₁') then
      let m₂ := m₁.div m₂
      let g := Nat.gcd k₁'.natAbs k₂'.natAbs
      let k₁ := k₂' / g
      let k₂ := -k₁' / g
      some (combineM c (p₂.mulMon' k₂ m₂ c) (p₁.mulConst' k₁ c), k₁, k₂, m₂)
    else if m₂.divides m₁ && k₂'.natAbs < k₁'.natAbs then
      let m₂ := m₁.div m₂
      let k₂ := -(k₁'.tdiv k₂')
      let r := k₁'.tmod k₂'
      some (.add r m₁ (combineM c (p₂.mulMon' k₂ m₂ c) p₁), 1, k₂, m₂)
    else match simpM? c whole k₂' m₂ p₂ p₁ with
      | some (p, k₁, k₂, m) =>
        if let some char := c then
          let k := (k₁' * k₁) % char
          if k == 0 then some (p, k₁, k₂, m) else some (.add k m₁ p, k₁, k₂, m)
        else some (.add (k₁' * k₁) m₁ p, k₁, k₂, m)
      | none => none
  | .num _ => none

/-- Whether `Poly::rewrite` takes the term `t` away: nothing is multiplied but by what's allowed. -/
def goes (whole : Bool) (k₂ : Int) (t : Int × Mon) : Bool := !whole || t.1 % k₂ == 0

/-- Whether `Poly::rewrite` rewrites the term `t` by `k₂ * m₂`: it goes, or a remainder of it is left. -/
def hit (whole : Bool) (k₂ : Int) (m₂ : Mon) (t : Int × Mon) : Bool :=
  m₂.divides t.2 && (goes whole k₂ t || decide (k₂.natAbs < t.1.natAbs))

/-- The factors of `p₁` and of `p₂` for the term `t`. -/
def factors (whole : Bool) (k₂ : Int) (t : Int × Mon) : Int × Int :=
  if goes whole k₂ t then cofactors k₂ t.1 else (1, -(t.1.tdiv k₂))

/-- `Poly::rewrite`: the terms before the first that's rewritten, what's left of that one, and those behind it. -/
def rewrite (c : Option Nat) (whole : Bool) (k₂ : Int) (m₂ : Mon) (b p : List (Int × Mon) × Int) :
    Option ((List (Int × Mon) × Int) × Int × Int × Mon) :=
  match p.1.dropWhile (fun t => !hit whole k₂ m₂ t) with
  | [] => none
  | t :: rest =>
    let (k₁, k) := factors whole k₂ t
    let new := mulMon c k (t.2.div m₂) b
    let (old, over) := if goes whole k₂ t then (mulConst c k₁ (rest, p.2), []) else ((rest, p.2), [(t.1.tmod k₂, t.2)])
    let e := sum c new old
    let front := ((p.1.takeWhile (fun t => !hit whole k₂ m₂ t)).map fun t => (modulo c (t.1 * k₁), t.2)).filter fun t => !drops c t.1
    some ((front ++ (over ++ e.1), e.2), k₁, k, t.2.div m₂)

theorem rewrite_cons (c : Option Nat) (whole : Bool) (k₂ : Int) (m₂ : Mon) (b : List (Int × Mon) × Int) (k : Int) (m : Mon)
    (a : List (Int × Mon)) (d : Int) (h : hit whole k₂ m₂ (k, m) = false) :
    rewrite c whole k₂ m₂ b ((k, m) :: a, d) = (rewrite c whole k₂ m₂ b (a, d)).map fun r =>
      if drops c (modulo c (k * r.2.1)) then r else (((modulo c (k * r.2.1), m) :: r.1.1, r.1.2), r.2) := by
  simp only [rewrite, List.dropWhile_cons, List.takeWhile_cons, h, Bool.not_false, ite_true]
  cases a.dropWhile (fun t => !hit whole k₂ m₂ t) with
  | nil => rfl
  | cons t rest =>
    simp only [Option.map_some, Option.some.injEq, List.map_cons, List.filter_cons]
    by_cases h' : drops c (modulo c (k * (factors whole k₂ t).1)) = true
    · simp only [h', ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    · simp only [h', Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.cons_append]

theorem rewrite_right (c : Option Nat) (whole : Bool) (k₂ : Int) (m₂ : Mon) (q p : Poly) :
    (simpM? c whole k₂ m₂ q p).map (fun r => (block r.1, r.2)) = rewrite c whole k₂ m₂ (block q) (block p) := by
  have d (k : Int) (m : Mon) : (!whole || decide (k₂ ∣ k)) = goes whole k₂ (k, m) := by
    rw [goes, Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Int.dvd_iff_emod_eq_zero]
  induction p with
  | num => simp [simpM?, rewrite, block]
  | add k m p ih =>
    rw [simpM?]
    simp only [d k m]
    cases h : m₂.divides m with
    | false =>
      have h' : hit whole k₂ m₂ (k, m) = false := by simp [hit, h]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, block]
      rw [rewrite_cons _ _ _ _ _ _ _ _ _ h', show ((block p).1, (block p).2) = block p from rfl, ← ih]
      simp only [Option.map_map]
      cases simpM? c whole k₂ m₂ q p with
      | none => rfl
      | some r => cases c with
        | none => simp [block, modulo, drops]
        | some c => by_cases h6 : k * r.2.1 % (c : Int) = 0 <;> simp [block, modulo, drops, h6]
    | true =>
      cases g : goes whole k₂ (k, m) with
      | true =>
        have h' : hit whole k₂ m₂ (k, m) = true := by simp [hit, h, g]
        simp only [Bool.true_and, ite_true, Option.map_some, combineM_right, mulMon'_right, mulConst'_right, rewrite, block,
          List.dropWhile_cons, List.takeWhile_cons, h', Bool.not_true, Bool.false_eq_true, ite_false, factors, g, cofactors,
          Nat.gcd_comm k₂.natAbs, List.map_nil, List.filter_nil, List.nil_append]
      | false =>
        by_cases l : k₂.natAbs < k.natAbs
        · have h' : hit whole k₂ m₂ (k, m) = true := by simp [hit, h, g, l]
          simp only [Bool.true_and, Bool.false_eq_true, ite_false, l, decide_true, ite_true, Option.map_some, combineM_right, mulMon'_right,
            rewrite, block, List.dropWhile_cons, List.takeWhile_cons, h', Bool.not_true, factors, g, List.map_nil, List.filter_nil,
            List.nil_append, List.cons_append]
        · have h' : hit whole k₂ m₂ (k, m) = false := by simp [hit, h, g, l]
          simp only [Bool.true_and, Bool.false_eq_true, ite_false, l, decide_false, block]
          rw [rewrite_cons _ _ _ _ _ _ _ _ _ h', show ((block p).1, (block p).2) = block p from rfl, ← ih]
          simp only [Option.map_map]
          cases simpM? c whole k₂ m₂ q p with
          | none => rfl
          | some r => cases c with
            | none => simp [block, modulo, drops]
            | some c => by_cases h6 : k * r.2.1 % (c : Int) = 0 <;> simp [block, modulo, drops, h6]

/-- `cancel_var_onto` -/
def cancelVarOnto (c : Int) (x : Nat) (p acc : List (Int × Mon) × Int) : List (Int × Mon) × Int :=
  let q := p.1.foldl (fun acc t =>
    let n := t.2.degreeOf x
    if n ≠ 0 ∧ t.1 % c ^ n = 0 then insert none (t.1 / c ^ n) (t.2.cancelVar x) acc else insert none t.1 t.2 acc) acc
  (q.1, q.2 + p.2)

theorem cancelVar'_right (c : Int) (x : Nat) (p acc : Poly) :
    block (Poly.cancelVar' c x p acc) = cancelVarOnto c x (block p) (block acc) := by
  have one (k : Int) (m : Mon) (p : Poly) : block (p.insert k m) = insert none k m (block p) := insert_right none k m p
  induction p generalizing acc with
  | num k => simpa [either, modulo, Poly.cancelVar', cancelVarOnto, block] using addConst_sum none acc k
  | add k m p ih =>
    rw [Poly.cancelVar']
    by_cases h : m.degreeOf x ≠ 0 ∧ k % c ^ m.degreeOf x = 0
    · have h' : (decide (m.degreeOf x > 0) && decide (c ^ m.degreeOf x ∣ k)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, Int.dvd_of_emod_eq_zero h.2⟩
      simp only [h', Bool.cond_true, ih, one]; simp [cancelVarOnto, block, h]
    · have h' : (decide (m.degreeOf x > 0) && decide (c ^ m.degreeOf x ∣ k)) = false := by
        rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
        exact fun ⟨h1, h2⟩ => h ⟨by omega, Int.emod_eq_zero_of_dvd h2⟩
      simp only [h', Bool.cond_false, ih, one]; simp [cancelVarOnto, block, h]

/-- `commonPart` (`src/Lean/Meta/Sym/Arith/Norm.lean`), copied line by line: it's `partial` there, so nothing can be proved about that one. -/
def commonPart : Poly → Poly → Poly
  | .num a, .num b => .num (min a b)
  | .num a, .add _ _ q => commonPart (.num a) q
  | .add _ _ p, .num b => commonPart p (.num b)
  | .add k₁ m₁ p, .add k₂ m₂ q =>
    match m₁.grevlex m₂ with
    | .eq => .add (min k₁ k₂) m₁ (commonPart p q)
    | .gt => commonPart p (.add k₂ m₂ q)
    | .lt => commonPart (.add k₁ m₁ p) q
termination_by p q => sizeOf p + sizeOf q

/-- `Poly::common_part`: the terms. -/
def common : List (Int × Mon) → List (Int × Mon) → List (Int × Mon)
  | (k, m) :: a, (l, n) :: b => match m.grevlex n with
    | .gt => common a ((l, n) :: b)
    | .lt => common ((k, m) :: a) b
    | .eq => (min k l, m) :: common a b
  | _, _ => []
termination_by a b => a.length + b.length

theorem commonPart_right (p q : Poly) :
    block (commonPart p q) = (common (block p).1 (block q).1, min (block p).2 (block q).2) := by
  fun_induction commonPart p q <;> simp_all [block, common]

end RingPolynomials

#print axioms RingPolynomials.powers_inj
#print axioms RingPolynomials.beq_right
#print axioms RingPolynomials.size_right
#print axioms RingPolynomials.length_right
#print axioms RingPolynomials.concat_right
#print axioms RingPolynomials.degree_right
#print axioms RingPolynomials.mulGo_right
#print axioms RingPolynomials.product_enough
#print axioms RingPolynomials.mul_right
#print axioms RingPolynomials.mulPow_right
#print axioms RingPolynomials.mul_nc_right
#print axioms RingPolynomials.lcm_right
#print axioms RingPolynomials.div_right
#print axioms RingPolynomials.divides_right
#print axioms RingPolynomials.sharesVar_right
#print axioms RingPolynomials.revlexWF_right
#print axioms RingPolynomials.revlex_right
#print axioms RingPolynomials.grevlex_right
#print axioms RingPolynomials.degreeOf_right
#print axioms RingPolynomials.cancelVar_right
#print axioms RingPolynomials.block_inj
#print axioms RingPolynomials.beq_right_poly
#print axioms RingPolynomials.addConst_sum
#print axioms RingPolynomials.addConst_right
#print axioms RingPolynomials.put_right
#print axioms RingPolynomials.insert_right
#print axioms RingPolynomials.concat_right_poly
#print axioms RingPolynomials.mulConst_right
#print axioms RingPolynomials.mulMon_right
#print axioms RingPolynomials.mulMonNcGo_right
#print axioms RingPolynomials.mulMon_nc_right
#print axioms RingPolynomials.combineGo_right
#print axioms RingPolynomials.combineC_right
#print axioms RingPolynomials.combine_right
#print axioms RingPolynomials.merge_enough
#print axioms RingPolynomials.combineM_right
#print axioms RingPolynomials.mulGo_right_poly
#print axioms RingPolynomials.mulGo_nc_right_poly
#print axioms RingPolynomials.mul_right_poly
#print axioms RingPolynomials.mul_nc_right_poly
#print axioms RingPolynomials.pow_right
#print axioms RingPolynomials.pow_nc_right
#print axioms RingPolynomials.divConst_right
#print axioms RingPolynomials.normEq0_right
#print axioms RingPolynomials.gcdCoeffsGo_right
#print axioms RingPolynomials.gcdCoeffs_right
#print axioms RingPolynomials.maxDegreeOf_right
#print axioms RingPolynomials.isSorted_right
#print axioms RingPolynomials.checkCoeffs_right
#print axioms RingPolynomials.checkNoUnitMon_right
#print axioms RingPolynomials.getConst_right
#print axioms RingPolynomials.isZero_right
#print axioms RingPolynomials.lc_right
#print axioms RingPolynomials.lm_right
#print axioms RingPolynomials.length_right_poly
#print axioms RingPolynomials.numTerms_right
#print axioms RingPolynomials.degree_right_poly
#print axioms RingPolynomials.divides_right_poly
#print axioms RingPolynomials.spol_is
#print axioms RingPolynomials.mulMon'_right
#print axioms RingPolynomials.mulConst'_right
#print axioms RingPolynomials.combine'_right
#print axioms RingPolynomials.spolBy_right
#print axioms RingPolynomials.spol_right
#print axioms RingPolynomials.spolM_right
#print axioms RingPolynomials.rewrite_right
#print axioms RingPolynomials.cancelVar'_right
#print axioms RingPolynomials.commonPart_right

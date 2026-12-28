module
import all Init.Data.Int.Linear
import all Lean.Meta.Tactic.Simp.Arith.Int.Simp
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Util
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Search
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.VarRename

/-!
# Linear polynomials: a block of terms for a chain of objects (spec 027 FR81, spec 006 FR19)

`grind`'s `cutsat` and `simp +arith` work on `Int.Internal.Linear.Poly`: `num k`, or `add k x p`. slean has the terms `(k, x)` of one in a
block, and the number at its end beside it (`engines/slean-base/src/linear.rs`, on `linarith.rs`). Here is proved, for each operation and for
all polynomials, that what slean's gives on the blocks of its arguments is the block of what Lean's own function gives on these: Lean's is
unfolded here, nothing is said about it. Two polynomials with one block are one (`block_inj`).

* **For polynomials in any order,** with a variable twice or a coefficient that's 0: a program can hand any to these functions.
* `combine` stops after a number of steps as Lean's does (`combine'_right`), and then puts the rest one behind the other. What a rule of
  `cutsat`'s makes of two polynomials, `p₁.mul k |>.combine (p₂.mul l)`, is made in one pass (`combine_multiples_right`).
* **Its value** where the search has given values to some of the variables (`eval?_right`): slean's asks for one variable after the other,
  too, and has none as soon as one has none. What it's given for a variable is what Lean's `assignment` has there, below its `size`.
* `gcdExt`, which calls itself in Lean, is two loops here (`gcdExt_right`).

The code counts the numbers that it makes, where they're objects in Lean (`engines/slean-base/src/heartbeats.rs`: `int`, `nat`, `nat_abs`,
`as_int`). Each of these gives the number that it's given, so nothing here speaks of them.

A variable is any number (`Nat`), a coefficient any integer.

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `walk`, `toPoly'_right` | `engines/slean-base/src/linear.rs` `Poly::of` | `6090b051` |
| `add_right` | `engines/slean-base/src/linear.rs` `Poly::add` | `d19133a2` |
| `asNum`, `isUnsatEq_right` | `engines/slean-base/src/linear.rs` `Poly::as_num` | `dc1d4236` |
| `isUnsatEq_right` | `engines/slean-base/src/linear.rs` `Poly::is_unsat_eq` | `387d8ac5` |
| `isValidEq_right`, `isUnsatDiseq_right`, `isZero_right` | `engines/slean-base/src/linear.rs` `Poly::is_zero` | `36f0610f` |
| `isUnsatLe_right` | `engines/slean-base/src/linear.rs` `Poly::is_unsat_le` | `25e6a5b7` |
| `isValidLe_right` | `engines/slean-base/src/linear.rs` `Poly::is_valid_le` | `01ddc6a1` |
| `addConst_right` | `engines/slean-base/src/linear.rs` `Poly::add_const` | `9708bd2f` |
| `insert` | `engines/slean-base/src/linarith.rs` `insert_turned` | `ffe3ee79` |
| `insert`: a row's | `engines/slean-base/src/linarith.rs` `Poly::insert` | `c6689bc2` |
| `insert_right` | `engines/slean-base/src/linear.rs` `Poly::insert` | `e231c7cf` |
| `norm` | `engines/slean-base/src/linarith.rs` `Poly::norm` | `df2ec2f5` |
| `norm_right` | `engines/slean-base/src/linear.rs` `Poly::norm` | `b4a41784` |
| `mergeTimes`, with 1 where there's no factor | `engines/slean-base/src/linarith.rs` `times` | `824d6e33` |
| `mergeTimes` | `engines/slean-base/src/linarith.rs` `combine_multiples` | `89ea2a02` |
| `combine_multiples_right` | `engines/slean-base/src/linear.rs` `Poly::combine_multiples` | `41129334` |
| `mergeTimes`, and the numbers | `engines/slean-base/src/linear.rs` `Poly::combine_times` | `6fb9b4c9` |
| `combine'_right`, with `mergeTimes 1 1` | `engines/slean-base/src/linear.rs` `Poly::combine_fuel` | `3a8b9e39` |
| `combine_right` | `engines/slean-base/src/linear.rs` `Poly::combine` | `3d635f4b` |
| `mul_right` | `engines/slean-base/src/linear.rs` `Poly::mul` | `c1479100` |
| `mul_right`: a row's | `engines/slean-base/src/linarith.rs` `Poly::mul` | `22344fa6` |
| `mul_right`: a row's, for a `k` that isn't 0 | `engines/slean-base/src/linarith.rs` `Poly::mul_each` | `c0968af1` |
| `div_right` | `engines/slean-base/src/linear.rs` `Poly::div` | `68c9ab7d` |
| `div_right`: a row's | `engines/slean-base/src/linarith.rs` `Poly::div` | `f1e74331` |
| `cdiv` as it's written | `engines/slean-base/src/linear.rs` `cdiv` | `e98c5283` |
| `bmodCoeffs_right` | `engines/slean-base/src/linear.rs` `Poly::bmod_coeffs` | `2cf9ca7c` |
| `bmod_text` | `engines/slean-base/src/linear.rs` `bmod` | `a2d512cb` |
| `cmod_text` | `engines/slean-base/src/linear.rs` `cmod` | `f25712c3` |
| `gcdCoeffs_right` | `engines/slean-base/src/linear.rs` `Poly::gcd_coeffs` | `98c5dc2a` |
| `gcdCoeffs'_right` | `engines/slean-base/src/linear.rs` `Poly::gcd_of_coeffs` | `ad3388f7` |
| `isUnsatDvd_right` | `engines/slean-base/src/linear.rs` `Poly::is_unsat_dvd` | `58e05551` |
| `leadCoeff_right` | `engines/slean-base/src/linear.rs` `Poly::lead_coeff` | `72039017` |
| `leadCoeff_right`: a row's | `engines/slean-base/src/linarith.rs` `Poly::lead_coeff` | `a2b1e74f` |
| `coeff_right` | `engines/slean-base/src/linear.rs` `Poly::coeff` | `e6924f0e` |
| `coeff_right`: a row's | `engines/slean-base/src/linarith.rs` `Poly::coeff` | `547ae515` |
| `tail_right` | `engines/slean-base/src/linear.rs` `Poly::tail` | `058aac50` |
| `isSorted_right` | `engines/slean-base/src/linear.rs` `Poly::is_sorted` | `4427d7ae` |
| `falling` | `engines/slean-base/src/linarith.rs` `Poly::is_sorted` | `1a5af0c5` |
| `checkCoeffs_right` | `engines/slean-base/src/linear.rs` `Poly::check_coeffs` | `594c9d2c` |
| `checkCoeffs_right`: a row's | `engines/slean-base/src/linarith.rs` `Poly::check_coeffs` | `0c27e75c` |
| `isMinus`, `isNegEq_right` | `engines/slean-base/src/linear.rs` `Poly::is_neg_eq` | `74df9d8d` |
| `pickVarToElim?_right` | `engines/slean-base/src/linear.rs` `Poly::pick_var_to_elim` | `55bc8d35` |
| `pick` | `engines/slean-base/src/linarith.rs` `Poly::pick_var_to_elim` | `07850d29` |
| `renameVars_right`, `reorder_right` | `engines/slean-base/src/linear.rs` `Poly::rename` | `1c5045f9` |
| `renameVars_right`: a row's | `engines/slean-base/src/linarith.rs` `Poly::rename` | `89e90825` |
| `eval?_right` | `engines/slean-base/src/linear.rs` `Poly::eval` | `21045599` |
| `eval?_right`, of the terms but the first | `engines/slean-base/src/linear.rs` `Poly::eval_rest` | `903c3303` |
| `value` | `engines/slean-base/src/linear.rs` `Poly::value` | `52ca8ae8` |
| `divisions`, `back`, `gcdExt_right` | `engines/slean-base/src/linear.rs` `gcd_ext` | `33884d8f` |
-/

open Int.Internal.Linear

namespace LinearPolynomials

/-- The terms of a polynomial, as `slean_base::linear::Poly` has them: in one block, in their order. -/
def terms : Poly → List (Int × Nat)
  | .num _ => []
  | .add k x p => (k, x) :: terms p

/-- The two parts of `slean_base::linear::Poly`. -/
def block (p : Poly) : List (Int × Nat) × Int := (terms p, p.getConst)

/-- Two polynomials with one block are the same, so the derived `==` on blocks is `==` on polynomials. -/
theorem block_inj {p q : Poly} (h : block p = block q) : p = q := by
  induction p generalizing q with
  | num k => cases q <;> simp_all [block, terms, Poly.getConst]
  | add k x p ih => cases q with
    | num => simp [block, terms] at h
    | add l y q =>
      simp only [block, terms, Poly.getConst, Prod.mk.injEq, List.cons.injEq] at h
      rw [h.1.1.1, h.1.1.2, ih (Prod.ext h.1.2 h.2)]

theorem add_right (k : Int) (x : Nat) (p : Poly) : block (.add k x p) = ((k, x) :: terms p, p.getConst) := rfl

theorem addConst_right (p : Poly) (k : Int) : block (p.addConst k) = (terms p, k + p.getConst) := by
  induction p with
  | num => rfl
  | add l x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    simp only [Poly.addConst, block, terms, Poly.getConst, ih.1, ih.2]

/-! ## The polynomial of an expression -/

/-- `Poly::of`: `todo` has what's left of the expression, each part with what it's multiplied by, the next one first. -/
def walk : List (Int × Expr) → List (Int × Nat) → Int → List (Int × Nat) × Int
  | [], ts, c => (ts, c)
  | (k, .num l) :: todo, ts, c => walk todo ts (c + k * l)
  | (k, .var x) :: todo, ts, c => walk todo (ts ++ [(k, x)]) c
  | (k, .neg a) :: todo, ts, c => walk ((-k, a) :: todo) ts c
  | (k, .add a b) :: todo, ts, c => walk ((k, a) :: (k, b) :: todo) ts c
  | (k, .sub a b) :: todo, ts, c => walk ((k, a) :: (-k, b) :: todo) ts c
  | (k, .mulL l a) :: todo, ts, c | (k, .mulR a l) :: todo, ts, c =>
    if l = 0 then walk todo ts c else walk ((k * l, a) :: todo) ts c
termination_by todo => (todo.map fun t => sizeOf t.2).sum

/-- What `Expr.toPoly'` puts in front of a polynomial, and what it adds to its number. -/
def collect (k : Int) : Expr → List (Int × Nat) × Int
  | .num l => ([], k * l)
  | .var x => ([(k, x)], 0)
  | .neg a => collect (-k) a
  | .add a b => ((collect k a).1 ++ (collect k b).1, (collect k a).2 + (collect k b).2)
  | .sub a b => ((collect k a).1 ++ (collect (-k) b).1, (collect k a).2 + (collect (-k) b).2)
  | .mulL l a | .mulR a l => if l = 0 then ([], 0) else collect (k * l) a

theorem walk_cons (e : Expr) (k : Int) (todo : List (Int × Expr)) (ts : List (Int × Nat)) (c : Int) :
    walk ((k, e) :: todo) ts c = walk todo (ts ++ (collect k e).1) (c + (collect k e).2) := by
  induction e generalizing k todo ts c with
  | num | var => simp [walk, collect]
  | neg a ih => rw [walk, ih, collect]
  | add a b iha ihb => rw [walk, iha, ihb]; simp [collect, Int.add_assoc]
  | sub a b iha ihb => rw [walk, iha, ihb]; simp [collect, Int.add_assoc]
  | mulL l a ih => rw [walk]; by_cases h : l = 0 <;> simp [h, collect, ih]
  | mulR a l ih => rw [walk]; by_cases h : l = 0 <;> simp [h, collect, ih]

theorem toPoly'_right (e : Expr) : block e.toPoly' = walk [(1, e)] [] 0 := by
  have go (e : Expr) (k : Int) (p : Poly) :
      block (Expr.toPoly'.go k e p) = ((collect k e).1 ++ terms p, (collect k e).2 + p.getConst) := by
    induction e generalizing k p with
    | num l =>
      by_cases h : l = 0
      · simp [Expr.toPoly'.go, collect, h, block]
      · simp [Expr.toPoly'.go, collect, h, addConst_right]
    | var x => simp [Expr.toPoly'.go, collect, block, terms, Poly.getConst]
    | neg a ih => simp [Expr.toPoly'.go, collect, ih]
    | add a b iha ihb | sub a b iha ihb =>
      have h := ihb
      simp only [block, Prod.mk.injEq] at h
      simp [Expr.toPoly'.go, collect, iha, (h _ _).1, (h _ _).2, Int.add_assoc]
    | mulL l a ih | mulR a l ih =>
      by_cases h : l = 0
      · simp [Expr.toPoly'.go, collect, h, block]
      · simp [Expr.toPoly'.go, collect, h, ih]
  rw [Expr.toPoly', go, walk_cons, walk]
  simp [terms, Poly.getConst]

/-! ## `insert`, `norm` -/

/-- A term into a row: in front of the first one whose variable is below its own, or that term's coefficient and its own where the variable is
the same (and that term gone where the sum is 0), or at the end. -/
def insert (k : Int) (x : Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [(k, x)]
  | (l, y) :: a => if y < x then (k, x) :: (l, y) :: a
    else if y = x then if k + l = 0 then a else (k + l, y) :: a
    else (l, y) :: insert k x a

theorem insert_right (k : Int) (x : Nat) (p : Poly) : block (p.insert k x) = (insert k x (terms p), p.getConst) := by
  induction p with
  | num => rfl
  | add l y p ih =>
    simp only [block, Prod.mk.injEq] at ih
    simp only [Poly.insert, terms, insert, cond_eq_ite, Nat.blt_eq, Int.add_def, beq_iff_eq]
    by_cases h : y < x
    · simp [h, block, terms, Poly.getConst]
    · by_cases h2 : x = y
      · subst h2
        by_cases h3 : k + l = 0 <;> simp [h3, block, terms, Poly.getConst]
      · simp [h, h2, Ne.symm h2, block, terms, Poly.getConst, ih.1, ih.2]

/-- The terms put in, from the last one to the first. -/
def norm (a : List (Int × Nat)) : List (Int × Nat) := a.foldr (fun (k, x) a => insert k x a) []

theorem norm_right (p : Poly) : block p.norm = (norm (terms p), p.getConst) := by
  induction p with
  | num => rfl
  | add k x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    rw [Poly.norm, insert_right, ih.1, ih.2]
    rfl

/-! ## `append`, `combine` -/

theorem append_right (p q : Poly) : block (p.append q) = (terms p ++ terms q, p.getConst + q.getConst) := by
  induction p with
  | num k => exact addConst_right q k
  | add k x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    simp [Poly.append, block, terms, Poly.getConst, ih.1, ih.2]

/-- `combine_fuel`: `out` is what's done so far. One step more while there's fuel and both have terms left; then what's left of both. -/
def merge : Nat → List (Int × Nat) → List (Int × Nat) → List (Int × Nat) → List (Int × Nat)
  | n + 1, (a, x) :: p, (b, y) :: q, out =>
    if x = y then merge n p q (if a + b = 0 then out else out ++ [(a + b, x)])
    else if y < x then merge n p ((b, y) :: q) (out ++ [(a, x)])
    else merge n ((a, x) :: p) q (out ++ [(b, y)])
  | _, p, q, out => out ++ p ++ q

theorem combine'_right (n : Nat) (p q : Poly) (out : List (Int × Nat)) :
    (merge n (terms p) (terms q) out, p.getConst + q.getConst) = (out ++ terms (p.combine' n q), (p.combine' n q).getConst) := by
  induction n generalizing p q out with
  | zero =>
    have h := append_right p q
    simp only [block, Prod.mk.injEq] at h
    simp [merge, Poly.combine', h.1, h.2]
  | succ n ih =>
    cases p with
    | num k => cases q with
      | num l => simp [Poly.combine', merge, terms, Poly.getConst]
      | add b y q =>
        have := ih (.num k) q (out ++ [(b, y)])
        have e (m : Nat) (out : List (Int × Nat)) (q : List (Int × Nat)) : merge m [] q out = out ++ q := by cases m <;> simp [merge]
        simp only [terms, e, Poly.getConst, Prod.mk.injEq] at this
        simp only [Poly.combine', terms, e, Poly.getConst, Prod.mk.injEq]
        exact ⟨by simpa using this.1, this.2⟩
    | add a x p => cases q with
      | num l =>
        have := ih p (.num l) (out ++ [(a, x)])
        have e (m : Nat) (out p : List (Int × Nat)) : merge m p [] out = out ++ p := by
          cases m <;> cases p <;> simp [merge]
        simp only [terms, e, Poly.getConst, Prod.mk.injEq] at this
        simp only [Poly.combine', terms, e, Poly.getConst, Prod.mk.injEq]
        exact ⟨by simpa using this.1, this.2⟩
      | add b y q =>
        simp only [Poly.combine', terms, merge, cond_eq_ite, Nat.blt_eq, beq_iff_eq, Poly.getConst]
        by_cases h : x = y
        · by_cases h2 : a + b = 0
          · simpa [h, h2] using ih p q out
          · simpa [h, h2, terms, Poly.getConst] using ih p q (out ++ [(a + b, y)])
        · by_cases h2 : y < x
          · simpa [h, h2, terms, Poly.getConst] using ih p (.add b y q) (out ++ [(a, x)])
          · simpa [h, h2, terms, Poly.getConst] using ih (.add a x p) q (out ++ [(b, y)])

theorem combine_right (p q : Poly) :
    block (p.combine q) = (merge 100000000 (terms p) (terms q) [], p.getConst + q.getConst) := by
  simpa [Poly.combine, block, hugeFuel] using (combine'_right 100000000 p q []).symm

/-- `combine_multiples`: the same with each term of `p` times `k` and each of `q` times `l`, multiplied when it's taken. -/
def mergeTimes (k l : Int) : Nat → List (Int × Nat) → List (Int × Nat) → List (Int × Nat) → List (Int × Nat)
  | n + 1, (a, x) :: p, (b, y) :: q, out =>
    if x = y then mergeTimes k l n p q (if k * a + l * b = 0 then out else out ++ [(k * a + l * b, x)])
    else if y < x then mergeTimes k l n p ((b, y) :: q) (out ++ [(k * a, x)])
    else mergeTimes k l n ((a, x) :: p) q (out ++ [(l * b, y)])
  | _, p, q, out => out ++ p.map (fun (a, x) => (k * a, x)) ++ q.map (fun (b, y) => (l * b, y))

theorem mergeTimes_eq (k l : Int) (n : Nat) (p q out : List (Int × Nat)) :
    mergeTimes k l n p q out = merge n (p.map fun (a, x) => (k * a, x)) (q.map fun (b, y) => (l * b, y)) out := by
  induction n generalizing p q out with
  | zero => simp [mergeTimes, merge]
  | succ n ih =>
    match p, q with
    | [], _ => simp [mergeTimes, merge]
    | _ :: _, [] => simp [mergeTimes, merge]
    | (a, x) :: p, (b, y) :: q =>
      simp only [mergeTimes, List.map_cons, merge, ih]

/-! ## `mul`, `div` -/

theorem mul_right (p : Poly) (k : Int) :
    block (p.mul k) = (if k = 0 then [] else (terms p).map fun (l, x) => (k * l, x), k * p.getConst) := by
  have h (p : Poly) : block (p.mul' k) = ((terms p).map fun (l, x) => (k * l, x), k * p.getConst) := by
    induction p with
    | num => rfl
    | add l x p ih =>
      simp only [block, Prod.mk.injEq] at ih
      simp [Poly.mul', block, terms, Poly.getConst, ih.1, ih.2]
  by_cases hk : k = 0
  · simp [Poly.mul, hk, block, terms, Poly.getConst]
  · simp [Poly.mul, hk, h]

/-- `combine_multiples`, whose `p` is empty where `k` is 0, and `q` where `l` is. -/
theorem combine_multiples_right (p q : Poly) (k l : Int) :
    block ((p.mul k).combine (q.mul l)) =
      (mergeTimes k l 100000000 (if k = 0 then [] else terms p) (if l = 0 then [] else terms q) [],
        k * p.getConst + l * q.getConst) := by
  have h (p : Poly) (k : Int) := mul_right p k
  simp only [block, Prod.mk.injEq] at h
  rw [combine_right, (h p k).1, (h p k).2, (h q l).1, (h q l).2, mergeTimes_eq]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl]

theorem div_right (p : Poly) (k : Int) :
    block (p.div k) = ((terms p).map fun (l, x) => (l / k, x), cdiv p.getConst k) := by
  induction p with
  | num => rfl
  | add l x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    simp [Poly.div, block, terms, Poly.getConst, ih.1, ih.2]

/-! ## Modulo a number -/

theorem bmodCoeffs_right (m : Nat) (p : Poly) :
    block (p.bmodCoeffs m) =
      (((terms p).map fun (l, x) => (Int.bmod l m, x)).filter fun (l, _) => !(l == 0), Int.bmod p.getConst m) := by
  induction p with
  | num => rfl
  | add l x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    by_cases h : Int.bmod l m = 0 <;> simp [Poly.bmodCoeffs, block, terms, Poly.getConst, h, ih.1, ih.2]

/-- `bmod` as it's written: `(m + 1) / 2` is taken of `m` as an `Int` there, as in Lean's. -/
theorem bmod_text (x : Int) (m : Nat) :
    Int.bmod x m = if x % (m : Int) < ((m : Int) + 1) / 2 then x % (m : Int) else x % (m : Int) - m := rfl

/-- `cmod` as it's written. -/
theorem cmod_text (a b : Int) : cmod a b = -(-a % b) := rfl

/-! ## What's asked of one -/

/-- The number of a polynomial without terms. -/
def asNum (b : List (Int × Nat) × Int) : Option Int := if b.1.isEmpty then some b.2 else none

theorem isUnsatEq_right (p : Poly) : p.isUnsatEq = (asNum (block p)).any (· != 0) := by
  cases p <;> simp [Poly.isUnsatEq, asNum, block, terms, Poly.getConst]

theorem isValidEq_right (p : Poly) : p.isValidEq = (asNum (block p)).any (· == 0) := by
  cases p <;> simp [Poly.isValidEq, asNum, block, terms, Poly.getConst]

theorem isUnsatDiseq_right (p : Poly) : p.isUnsatDiseq = (asNum (block p)).any (· == 0) := by
  cases p with
  | num k => by_cases h : k = 0 <;> simp [Poly.isUnsatDiseq, asNum, block, terms, Poly.getConst, h]
  | add => simp [Poly.isUnsatDiseq, asNum, block, terms]

theorem isZero_right (p : Poly) : p.isZero = (asNum (block p)).any (· == 0) := by
  cases p with
  | num k => by_cases h : k = 0 <;> simp [Poly.isZero, asNum, block, terms, Poly.getConst, h]
  | add => simp [Poly.isZero, asNum, block, terms]

theorem isUnsatLe_right (p : Poly) : p.isUnsatLe = (asNum (block p)).any fun k => !decide (k < 0) && k != 0 := by
  cases p with
  | num k => simp only [Poly.isUnsatLe, asNum, block, terms, Poly.getConst]; rw [Bool.eq_iff_iff]; simp; omega
  | add => simp [Poly.isUnsatLe, asNum, block, terms]

theorem isValidLe_right (p : Poly) : p.isValidLe = (asNum (block p)).any fun k => decide (k < 0) || k == 0 := by
  cases p with
  | num k => simp only [Poly.isValidLe, asNum, block, terms, Poly.getConst]; rw [Bool.eq_iff_iff]; simp; omega
  | add => simp [Poly.isValidLe, asNum, block, terms]

theorem gcdCoeffs_right (p : Poly) (k : Int) :
    p.gcdCoeffs k = (terms p).foldl (fun g (l, _) => ((l.natAbs.gcd g.natAbs : Nat) : Int)) k := by
  induction p generalizing k with
  | num => rfl
  | add l x p ih => rw [Poly.gcdCoeffs, ih]; rfl

/-- `Poly::gcd_of_coeffs`: until it's 1. -/
def gcds : List (Int × Nat) → Nat
  | [] => 1
  | (k, _) :: a => go k.natAbs a
where
  go (g : Nat) : List (Int × Nat) → Nat
    | [] => g
    | (l, _) :: a => if g = 1 then g else go (g.gcd l.natAbs) a

theorem gcdCoeffs'_right (p : Poly) : p.gcdCoeffs' = gcds (terms p) := by
  have go (k : Nat) (p : Poly) : Poly.gcdCoeffs'.go k p = gcds.go k (terms p) := by
    induction p generalizing k with
    | num => simp [Poly.gcdCoeffs'.go, terms, gcds.go]
    | add l x p ih =>
      rw [Poly.gcdCoeffs'.go, terms, gcds.go]
      by_cases h : k = 1 <;> simp [h, ih]
  cases p with
  | num => rfl
  | add k x p => simp only [Poly.gcdCoeffs', terms, gcds, go]

theorem isUnsatDvd_right (p : Poly) (k : Int) : p.isUnsatDvd k = !((block p).2 % p.gcdCoeffs k == 0) := rfl

theorem leadCoeff_right (p : Poly) : p.leadCoeff = ((terms p).head?.map (·.1)).getD 1 := by
  cases p <;> simp [Poly.leadCoeff, terms]

theorem coeff_right (p : Poly) (x : Nat) : p.coeff x = (((terms p).find? (·.2 == x)).map (·.1)).getD 0 := by
  induction p with
  | num => rfl
  | add k y p ih =>
    simp only [Poly.coeff, terms, List.find?_cons, cond_eq_ite, Nat.beq_eq_true_eq]
    by_cases h : x = y
    · simp [h]
    · have : (y == x) = false := by simpa using Ne.symm h
      simp [h, this, ih]

theorem tail_right (p : Poly) : block p.tail = ((terms p).drop 1, p.getConst) := by
  cases p <;> simp [Poly.tail, block, terms, Poly.getConst]

/-- Each variable below the one in front of it (`windows(2)`). -/
def falling : List (Int × Nat) → Bool
  | (_, x) :: (l, y) :: a => decide (y < x) && falling ((l, y) :: a)
  | _ => true

theorem isSorted_right (p : Poly) : p.isSorted = falling (terms p) := by
  have go (k : Int) (x : Nat) (p : Poly) : Poly.isSorted.go (some x) p = falling ((k, x) :: terms p) := by
    induction p generalizing k x with
    | num => rfl
    | add l y p ih => simp only [Poly.isSorted.go, terms, falling, ih l y, gt_iff_lt]
  cases p with
  | num => rfl
  | add k x p => exact go k x p

theorem checkCoeffs_right (p : Poly) : p.checkCoeffs = (terms p).all fun (k, _) => !(k == 0) := by
  induction p with
  | num => rfl
  | add k x p ih => simp only [Poly.checkCoeffs, terms, List.all_cons, ih]; rfl

/-! ## What's asked of two -/

theorem beq_right (p q : Poly) : (p == q) = (block p == block q) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => h ▸ rfl, block_inj⟩

/-- `is_neg_eq`, of the terms: one that's as long, with each coefficient the other's negated. -/
def isMinus (a b : List (Int × Nat)) : Bool :=
  a.length == b.length && (a.zip b).all fun ((k, x), (l, y)) => k == -l && x == y

theorem isNegEq_right (p q : Poly) : p.isNegEq q = (isMinus (terms p) (terms q) && p.getConst == -q.getConst) := by
  induction p generalizing q with
  | num => cases q <;> simp [Poly.isNegEq, isMinus, terms, Poly.getConst]
  | add k x p ih => cases q with
    | num => simp [Poly.isNegEq, isMinus, terms]
    | add l y q =>
      rw [Poly.isNegEq, ih, Bool.eq_iff_iff]
      simp [isMinus, terms, Poly.getConst]; grind

/-! ## `pickVarToElim?` -/

/-- `pick_var_to_elim`: `best` is the one so far. -/
def pick : List (Int × Nat) → Option (Int × Nat)
  | [] => none
  | t :: a => some (go t a)
where
  go (best : Int × Nat) : List (Int × Nat) → Int × Nat
    | [] => best
    | t :: a => if best.1.natAbs = 1 then best else go (if t.1.natAbs < best.1.natAbs then t else best) a

theorem pickVarToElim?_right (p : Poly) : p.pickVarToElim? = pick (terms p) := by
  have go (k : Int) (x : Nat) (p : Poly) : Poly.pickVarToElim?.go k x p = pick.go (k, x) (terms p) := by
    induction p generalizing k x with
    | num => rw [Poly.pickVarToElim?.go]; simp [terms, pick.go]
    | add l y p ih =>
      rw [Poly.pickVarToElim?.go]
      have h : (k == 1 || k == -1) = decide (k.natAbs = 1) := by rw [Bool.eq_iff_iff]; simp; omega
      simp only [h, terms, pick.go]
      by_cases h : k.natAbs = 1
      · simp [h]
      · by_cases h2 : l.natAbs < k.natAbs <;> simp [h, h2, ih]
  cases p <;> simp [Poly.pickVarToElim?, terms, pick, go]

/-! ## New variables -/

theorem reorder_right (p : Poly) (old2new : Array Nat) :
    block (p.reorder old2new) = ((terms p).map fun (k, x) => (k, old2new[x]!), p.getConst) := by
  induction p with
  | num => rfl
  | add k x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    simp [Poly.reorder, block, terms, Poly.getConst, ih.1, ih.2]

theorem renameVars_right (p : Poly) (f : Lean.Meta.Grind.VarRename) :
    block (p.renameVars f) = ((terms p).map fun (k, x) => (k, f x), p.getConst) := by
  induction p with
  | num => rfl
  | add k x p ih =>
    simp only [block, Prod.mk.injEq] at ih
    simp [Poly.renameVars, block, terms, Poly.getConst, ih.1, ih.2]

/-! ## Its value -/

/-- The sum of the terms' values and `v`, from left to right; `none` where a variable has none. -/
def value (a : Lean.PArray Rat) : List (Int × Nat) → Rat → Option Rat
  | [], v => some v
  | (k, x) :: ts, v => if h : x < a.size then value a ts (v + k * a[x]) else none

theorem eval?_right (a : Lean.PArray Rat) (p : Poly) (v : Rat) :
    Poly.eval?.go a v p = (value a (terms p) v).map (· + (p.getConst : Rat)) := by
  induction p generalizing v with
  | num => rfl
  | add k x p ih =>
    simp only [Poly.eval?.go, terms, value, Poly.getConst]
    split
    · exact ih _
    · rfl

/-! ## The extended Euclidean algorithm -/

/-- `gcd_ext`'s first loop: what's left, and the quotients, the last one first. -/
def divisions (a b : Int) (qs : List Int) : Int × List Int :=
  if b = 0 then (a, qs) else divisions b (a % b) (a / b :: qs)
termination_by b.natAbs
decreasing_by have := Int.emod_nonneg a ‹_›; have := Int.emod_lt a ‹_›; omega

/-- Its second one. -/
def back : List Int → Int × Int → Int × Int
  | [], f => f
  | q :: qs, (α, β) => back qs (β, α - q * β)

def gcdLoops (a b : Int) : Int × Int × Int :=
  let (a, qs) := divisions a b []
  let g : Int := a.natAbs
  (g, back qs (a / g, 0))

/-- The text of Lean's `gcdExt`. (It's `partial`, so nothing can be proved of the function itself.) -/
def IsGcdExt (f : Int → Int → Int × Int × Int) : Prop := ∀ a b, f a b =
  if b = 0 then
    ((a.natAbs : Int), if a = 0 then 0 else a / a.natAbs, 0)
  else
    let (g, α, β) := f b (a % b)
    (g, β, α - (a / b) * β)

theorem gcdExt_right {f : Int → Int → Int × Int × Int} (text : IsGcdExt f) (a b : Int) : gcdLoops a b = f a b := by
  have both qs : ((divisions a b qs).1.natAbs : Int) = (f a b).1 ∧
      back (divisions a b qs).2 ((divisions a b qs).1 / ((divisions a b qs).1.natAbs : Int), 0) = back qs (f a b).2 := by
    induction a, b, qs using divisions.induct with
    | case1 a qs =>
      rw [divisions, text]
      by_cases h : a = 0 <;> simp [h]
    | case2 a b qs h ih =>
      rw [divisions, ite_eq_right h, text a b, ite_eq_right h]
      exact ih
  exact Prod.ext (both []).1 (both []).2

end LinearPolynomials

#print axioms LinearPolynomials.eval?_right
#print axioms LinearPolynomials.gcdExt_right
#print axioms LinearPolynomials.block_inj
#print axioms LinearPolynomials.add_right
#print axioms LinearPolynomials.addConst_right
#print axioms LinearPolynomials.toPoly'_right
#print axioms LinearPolynomials.insert_right
#print axioms LinearPolynomials.norm_right
#print axioms LinearPolynomials.append_right
#print axioms LinearPolynomials.combine'_right
#print axioms LinearPolynomials.combine_right
#print axioms LinearPolynomials.combine_multiples_right
#print axioms LinearPolynomials.mul_right
#print axioms LinearPolynomials.div_right
#print axioms LinearPolynomials.bmodCoeffs_right
#print axioms LinearPolynomials.bmod_text
#print axioms LinearPolynomials.cmod_text
#print axioms LinearPolynomials.isUnsatEq_right
#print axioms LinearPolynomials.isValidEq_right
#print axioms LinearPolynomials.isUnsatDiseq_right
#print axioms LinearPolynomials.isZero_right
#print axioms LinearPolynomials.isUnsatLe_right
#print axioms LinearPolynomials.isValidLe_right
#print axioms LinearPolynomials.gcdCoeffs_right
#print axioms LinearPolynomials.gcdCoeffs'_right
#print axioms LinearPolynomials.isUnsatDvd_right
#print axioms LinearPolynomials.leadCoeff_right
#print axioms LinearPolynomials.coeff_right
#print axioms LinearPolynomials.tail_right
#print axioms LinearPolynomials.isSorted_right
#print axioms LinearPolynomials.checkCoeffs_right
#print axioms LinearPolynomials.beq_right
#print axioms LinearPolynomials.isNegEq_right
#print axioms LinearPolynomials.pickVarToElim?_right
#print axioms LinearPolynomials.reorder_right
#print axioms LinearPolynomials.renameVars_right

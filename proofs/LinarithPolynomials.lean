module
import all Init.Grind.Ordered.Linarith
import all Lean.Meta.Tactic.Grind.Arith.Linear.Util
import all Lean.Meta.Tactic.Grind.Arith.Linear.Inv
import all Lean.Meta.Tactic.Grind.Arith.Linear.VarRename
import all Lean.Meta.Tactic.Grind.Arith.Linear.LinearM
import all Lean.Meta.Tactic.Grind.Arith.Linear.Search
import all Lean.Meta.Tactic.Grind.VarRename
import all Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

/-!
# `grind`'s linear polynomials: a block of terms for a chain of objects; and its rational numbers (spec 027 FR81, spec 006 FR19)

`grind`'s solver for linear arithmetic works on polynomials, `Lean.Grind.Linarith.Poly`: `nil`, or `add k v p`, a coefficient, a variable and
the rest. slean has the terms of one in a block (`engines/slean-base/src/linarith.rs`). Here is proved, for each operation of the solver's and
for all polynomials, that what slean's gives on the blocks of its arguments is the block of what Lean's own function gives on these: Lean's is
unfolded here, nothing is said about it. Two polynomials with one block are one (`block_inj`), so what follows from the results is the same,
too: which variable goes, what a rule leaves, and whether nothing is left.

* **For polynomials in any order,** also where the solver has normal ones only: a variable twice, a coefficient that's 0. A program can hand
  any to it.
* `insert` works on the block turned round, whose first term stands last, so that `norm` moves nothing for a chain that's in order
  (`insertTurned_reverse`, `norm_right`).
* **Two products and their sum in one go:** what each rule makes of two constraints, `p.mul k |>.combine (q.mul l)`, is one merge
  (`combineMultiples_right`), and `combine` is that without a `mul`, which gives what `mul 1` does (`combine_right`).

The values that the search gives to variables are rational numbers, Lean's `Rat`. slean has a numerator and a denominator
(`engines/slean-base/src/rational.rs`). Each operator gives the two that Lean's function gives, for all numbers.

The code counts the numbers that it makes, where they're objects in Lean (`engines/slean-base/src/heartbeats.rs`: `int`, `nat`, `nat_abs`,
`as_int`). Each of these gives the number that it's given, so nothing here speaks of them.

A variable is any number (`Nat`), and so is each part of a coefficient or a fraction.

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `coeff_right` | `engines/slean-base/src/linarith.rs` `Poly::coeff` | `547ae515` |
| `insert_by_turning` | `engines/slean-base/src/linarith.rs` `Poly::insert` | `c6689bc2` |
| `insertTurned` | `engines/slean-base/src/linarith.rs` `insert_turned` | `ffe3ee79` |
| `norm` | `engines/slean-base/src/linarith.rs` `Poly::norm` | `df2ec2f5` |
| `append_right` | `engines/slean-base/src/linarith.rs` `Poly::append` | `3fc65ab7` |
| `times_right` | `engines/slean-base/src/linarith.rs` `times` | `824d6e33` |
| `merge`, `combineMultiples` | `engines/slean-base/src/linarith.rs` `combine_multiples` | `89ea2a02` |
| `combine_right` | `engines/slean-base/src/linarith.rs` `Poly::combine` | `cb63d0d8` |
| `mul'_right` | `engines/slean-base/src/linarith.rs` `Poly::mul_each` | `c0968af1` |
| `mul_right` | `engines/slean-base/src/linarith.rs` `Poly::mul` | `22344fa6` |
| `leadCoeff_right` | `engines/slean-base/src/linarith.rs` `Poly::lead_coeff` | `a2b1e74f` |
| `gcdCoeffs_right` | `engines/slean-base/src/linarith.rs` `Poly::gcd_coeffs` | `24b17ef1` |
| `div_right` | `engines/slean-base/src/linarith.rs` `Poly::div` | `f1e74331` |
| `pick` | `engines/slean-base/src/linarith.rs` `Poly::pick_var_to_elim` | `07850d29` |
| `isSorted` | `engines/slean-base/src/linarith.rs` `Poly::is_sorted` | `1a5af0c5` |
| `checkCoeffs_right` | `engines/slean-base/src/linarith.rs` `Poly::check_coeffs` | `0c27e75c` |
| `renameVars_right` | `engines/slean-base/src/linarith.rs` `Poly::rename` | `89e90825` |
| `go` | `ports/slean-init/src/tactics/init/grind/ordered/linarith.rs` `add_terms` | `985c21f5` |
| `toPoly'_right` | `ports/slean-init/src/tactics/init/grind/ordered/linarith.rs` `block_of` | `f2dc33c0` |
| `new` | `engines/slean-base/src/rational.rs` `Rational::new` | `39d7f095` |
| `without` | `engines/slean-base/src/rational.rs` `Rational::without` | `f335e9b6` |
| `by_right` | `engines/slean-base/src/rational.rs` `by` | `c678b7b4` |
| `over_right` | `engines/slean-base/src/rational.rs` `over` | `23fca891` |
| `sum` | `engines/slean-base/src/rational.rs` `Rational::sum` | `49932e14` |
| `add_right` | `engines/slean-base/src/rational.rs` `Rational::plus` | `0fb64383` |
| `sub_right` | `engines/slean-base/src/rational.rs` `Rational::minus` | `9c1f7175` |
| `times` | `engines/slean-base/src/rational.rs` `Rational::times` | `2705865c` |
| `inverse` | `engines/slean-base/src/rational.rs` `Rational::inverse` | `e92a805a` |
| `ratDiv_right` | `engines/slean-base/src/rational.rs` `Rational::quotient` | `6b78bf23` |
| `neg_right` | `engines/slean-base/src/rational.rs` `Rational::negated` | `89f0fa5e` |
| `floor_right` | `engines/slean-base/src/rational.rs` `Rational::floor` | `2a2ea6c5` |
| `ceil_right` | `engines/slean-base/src/rational.rs` `Rational::ceil` | `92018c7d` |
| `is_right` | `engines/slean-base/src/rational.rs` `Rational::is` | `c3ff4eee` |
| `cmp` | `engines/slean-base/src/rational.rs` `Rational::cmp` | `689fd480` |
| `eval` | `ports/slean-meta-arena/src/grind/linear/values.rs` `eval` | `f78d78ea` |
| `lower_as_upper` | `ports/slean-meta-arena/src/grind/linear/values.rs` `bound_of` | `8c21761d` |
| `middle_right` | `ports/slean-meta-arena/src/grind/linear/values.rs` `rational_between` | `96fcda63` |
| `combineMultiples_right` | `ports/slean-meta-arena/src/grind/linear/cnstr.rs` `resolved` | `c64e9089` |
| `combineMultiples_right` | `ports/slean-meta-arena/src/grind/linear/cnstr.rs` `ineq_without` | `524987e3` |
| `combineMultiples_right` | `ports/slean-meta-arena/src/grind/linear/cnstr.rs` `eq_without` | `2b5d40ef` |
| `combineMultiples_right`, `combineMultiples_one` | `ports/slean-meta-arena/src/grind/linear/cnstr.rs` `diseq_without` | `24845157` |
-/

open Lean.Grind.Linarith

namespace LinarithPolynomials

/-- A term: its coefficient and its variable. -/
abbrev Term := Int × Nat

/-- The terms of a polynomial, as `slean_base::linarith::Poly` has them: in one block. -/
def block : Poly → List Term
  | .nil => []
  | .add k v p => (k, v) :: block p

/-- Two polynomials with one block are the same, so `==` on blocks is `==` on polynomials. -/
theorem block_inj {p q : Poly} (h : block p = block q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [block]
  | add k v p ih => cases q with
    | nil => simp [block] at h
    | add l w q => simp only [block, List.cons.injEq, Prod.mk.injEq] at h; rw [h.1.1, h.1.2, ih h.2]

theorem beq_right (p q : Poly) : (p == q) = (block p == block q) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => h ▸ rfl, block_inj⟩

theorem coeff_right (p : Poly) (x : Nat) :
    p.coeff x = ((block p).find? (·.2 == x)).elim 0 (·.1) := by
  induction p with
  | nil => rfl
  | add k v p ih =>
    simp only [Poly.coeff, block, List.find?_cons, ih, Bool.cond_eq_ite, beq_iff_eq]
    by_cases h : x = v
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.2 (Ne.symm h)]

/-! ## `insert`, `norm` -/

/-- `Poly.insert` on a block. -/
def insert (k : Int) (v : Nat) : List Term → List Term
  | [] => [(k, v)]
  | (l, w) :: a =>
    if w < v then (k, v) :: (l, w) :: a
    else if w = v then if k + l = 0 then a else (k + l, w) :: a
    else (l, w) :: insert k v a

theorem insert_right (k : Int) (v : Nat) (p : Poly) : block (p.insert k v) = insert k v (block p) := by
  induction p with
  | nil => rfl
  | add l w p ih =>
    simp only [Poly.insert, block, insert, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq, beq_iff_eq, eq_comm (a := v)]
    by_cases h : w < v
    · simp [h, block]
    · by_cases h' : w = v
      · by_cases h'' : k + l = 0 <;> simp_all [block]
      · simp [h, h', block, ih]

/-- `rposition`: the last place whose element is as asked. -/
def rposition (f : Term → Bool) (t : List Term) : Option Nat := (t.reverse.findIdx? f).map (t.length - 1 - ·)

/-- `insert_turned`: the first term stands last. -/
def insertTurned (t : List Term) (k : Int) (v : Nat) : List Term :=
  match rposition (·.2 ≤ v) t with
  | some i =>
    if (t[i]?.getD (0, 0)).2 = v then
      let sum := k + (t[i]?.getD (0, 0)).1
      if sum = 0 then t.eraseIdx i else t.set i (sum, (t[i]?.getD (0, 0)).2)
    else t.insertIdx (i + 1) (k, v)
  | none => t.insertIdx 0 (k, v)

theorem rposition_append (f : Term → Bool) (t : List Term) (x : Term) :
    rposition f (t ++ [x]) = if f x then some t.length else rposition f t := by
  simp only [rposition, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.findIdx?_cons, List.length_append, List.length_cons, List.length_nil]
  by_cases h : f x
  · simp [h]
  · simp only [h, Bool.false_eq_true, ite_false, Option.map_map]
    congr 1; funext i; simp only [Function.comp_apply]; omega

theorem rposition_lt {f : Term → Bool} {t : List Term} {i : Nat} (h : rposition f t = some i) : i < t.length := by
  simp only [rposition, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  have := (List.findIdx?_eq_some_iff_findIdx_eq.1 hj).1
  simp only [List.length_reverse] at this
  omega

theorem insertIdx_append (a b : List Term) (i : Nat) (x : Term) (h : i ≤ a.length) :
    (a ++ b).insertIdx i x = a.insertIdx i x ++ b := by
  induction a generalizing i with
  | nil => simp at h; simp [h]
  | cons y a ih => cases i with
    | zero => simp
    | succ i => simp only [List.length_cons] at h; simp [ih i (by omega)]

theorem insertTurned_reverse (k : Int) (v : Nat) (a : List Term) :
    insertTurned a.reverse k v = (insert k v a).reverse := by
  induction a with
  | nil => simp [insertTurned, rposition, insert]
  | cons t a ih =>
    obtain ⟨l, w⟩ := t
    simp only [insertTurned, List.reverse_cons, rposition_append, decide_eq_true_eq, insert] at ih ⊢
    by_cases h : w ≤ v
    · simp only [h, ite_true, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
      by_cases h' : w = v
      · by_cases h'' : k + l = 0 <;>
          simp [h', h'', List.eraseIdx_append_of_length_le]
      · have : w < v := by omega
        rw [ite_eq_right h', ite_eq_left this]
        rw [show (a.reverse).length + 1 = (a.reverse ++ [(l, w)]).length by simp, List.insertIdx_length_self]
        simp
    · have h1 : ¬ w < v := by omega
      have h2 : ¬ w = v := by omega
      simp only [h, ite_false, h1, h2, List.reverse_cons]
      rw [← ih]
      cases hf : rposition (fun x => decide (x.2 ≤ v)) a.reverse with
      | none => simp
      | some i =>
        have hi := rposition_lt hf
        simp only [List.getElem?_append_left hi]
        split
        · split
          · rw [List.eraseIdx_append_of_lt_length hi]
          · rw [List.set_append_left _ _ hi]
        · rw [insertIdx_append _ _ _ _ (by omega)]

/-- `Poly::norm`: from the last term to the first. -/
def norm (a : List Term) : List Term := (a.reverse.foldl (fun t (k, v) => insertTurned t k v) []).reverse

theorem norm_right (p : Poly) : block p.norm = norm (block p) := by
  have go (a : List Term) : a.foldr (fun t r => insertTurned r t.1 t.2) [] = (a.foldr (fun t r => insert t.1 t.2 r) []).reverse := by
    induction a with
    | nil => rfl
    | cons t a ih => rw [List.foldr_cons, ih, insertTurned_reverse]; rfl
  simp only [norm, List.foldl_reverse, go, List.reverse_reverse]
  induction p with
  | nil => rfl
  | add k v p ih => simp only [Poly.norm, insert_right, ih, block, List.foldr_cons]

/-- `Poly::insert`: turned round, put in, turned back. -/
theorem insert_by_turning (k : Int) (v : Nat) (p : Poly) :
    block (p.insert k v) = (insertTurned (block p).reverse k v).reverse := by
  rw [insertTurned_reverse, List.reverse_reverse, insert_right]

/-! ## `append`, `mul`, `combine` -/

theorem append_right (p q : Poly) : block (p.append q) = block p ++ block q := by
  induction p <;> simp_all [Poly.append, block]

theorem mul'_right (p : Poly) (k : Int) : block (p.mul' k) = (block p).map fun t => (k * t.1, t.2) := by
  induction p <;> simp_all [Poly.mul', block]

theorem mul_right (p : Poly) (k : Int) :
    block (p.mul k) = if k = 0 then [] else (block p).map fun t => (k * t.1, t.2) := by
  by_cases h : k = 0 <;> simp [Poly.mul, h, block, mul'_right]

/-- `times`: without a factor what 1 gives. -/
theorem times_right (k : Option Int) (a : Int) : (match k with | none => a | some k => k * a) = k.getD 1 * a := by
  cases k <;> simp

/-- `combine_multiples`: the terms of `p` times `k` and those of `q` times `l`, merged; after `fuel` steps what's left of both. -/
def merge (k l : Int) : Nat → List Term → List Term → List Term
  | fuel + 1, (a, x) :: p, (b, y) :: q =>
    if x = y then
      if k * a + l * b = 0 then merge k l fuel p q else (k * a + l * b, x) :: merge k l fuel p q
    else if y < x then (k * a, x) :: merge k l fuel p ((b, y) :: q)
    else (l * b, y) :: merge k l fuel ((a, x) :: p) q
  | _, p, q => p.map (fun t => (k * t.1, t.2)) ++ q.map fun t => (l * t.1, t.2)

theorem merge_right' (p q : Poly) (k l : Int) (fuel : Nat) (h : (block p).length + (block q).length ≤ fuel) :
    block ((p.mul' k).combine (q.mul' l)) = merge k l fuel (block p) (block q) := by
  induction fuel generalizing p q with
  | zero =>
    cases p <;> cases q <;> simp_all [block, merge, Poly.mul', Poly.combine]
  | succ fuel ih =>
    cases p with
    | nil => simp [Poly.mul', Poly.combine, block, merge, mul'_right]
    | add a x p =>
      cases q with
      | nil => simp [Poly.mul', Poly.combine, block, merge, mul'_right]
      | add b y q =>
        simp only [block, List.length_cons] at h
        have h1 := ih p q (by omega)
        have h2 := ih p (.add b y q) (by simp only [block, List.length_cons]; omega)
        have h3 := ih (.add a x p) q (by simp only [block, List.length_cons]; omega)
        simp only [Poly.mul', block] at h1 h2 h3 ⊢
        rw [Poly.combine, merge]
        simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.blt_eq, beq_iff_eq]
        split
        · split <;> simp only [block, h1]
        · split <;> simp only [block, h2, h3]

/-- `combine_multiples`: a side whose factor is 0 is none. -/
def combineMultiples (p : List Term) (k : Int) (q : List Term) (l : Int) (fuel : Nat) : List Term :=
  merge k l fuel (if k = 0 then [] else p) (if l = 0 then [] else q)

/-- Each rule here lets it take as many steps as a word can say, which is more than there are terms. -/
theorem combineMultiples_right (p q : Poly) (k l : Int) (fuel : Nat) (h : (block p).length + (block q).length ≤ fuel) :
    combineMultiples (block p) k (block q) l fuel = block ((p.mul k).combine (q.mul l)) := by
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp only [combineMultiples, Poly.mul, hk, hl, beq_iff_eq, ite_true, ite_false]
  · exact (merge_right' .nil .nil 0 0 fuel (by simp [block])).symm
  · exact (merge_right' .nil q 0 l fuel (by simp only [block, List.length_nil]; omega)).symm
  · exact (merge_right' p .nil k 0 fuel (by simp only [block, List.length_nil]; omega)).symm
  · exact (merge_right' p q k l fuel h).symm

theorem mul_one (p : Poly) : p.mul 1 = p := by
  induction p with
  | nil => rfl
  | add k v p ih => simp_all [Poly.mul, Poly.mul']

theorem combine_right (p q : Poly) (fuel : Nat) (h : (block p).length + (block q).length ≤ fuel) :
    combineMultiples (block p) 1 (block q) 1 fuel = block (p.combine q) := by
  rw [combineMultiples_right p q 1 1 fuel h, mul_one, mul_one]

/-! ## What's asked of one -/

theorem leadCoeff_right (p : Poly) : p.leadCoeff = ((block p).head?.elim 1 (·.1)) := by cases p <;> rfl

theorem gcdCoeffs_right (p : Poly) : p.gcdCoeffs = match block p with
    | [] => 1
    | t :: a => a.foldl (fun g t => g.gcd t.1.natAbs) t.1.natAbs := by
  have go (p : Poly) (g : Nat) : p.gcdCoeffsAux g = (block p).foldl (fun g t => g.gcd t.1.natAbs) g := by
    induction p generalizing g with
    | nil => rfl
    | add k v p ih =>
      simp only [Poly.gcdCoeffsAux, block, List.foldl_cons, ih, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
  cases p with
  | nil => rfl
  | add k v p => simp only [Poly.gcdCoeffs, block, go]

theorem div_right (p : Poly) (k : Int) : block (p.div k) = (block p).map fun t => (t.1 / k, t.2) := by
  induction p <;> simp_all [Poly.div, block]

/-- `pick_var_to_elim`: `best` so far, until its coefficient is 1 or -1. -/
def pick (best : Term) : List Term → Term
  | [] => best
  | t :: a => if best.1.natAbs = 1 then best else pick (if t.1.natAbs < best.1.natAbs then t else best) a

theorem pickVarToElim_right (p : Poly) : p.pickVarToElim? = match block p with
    | [] => none
    | t :: a => some (pick t a) := by
  have go (p : Poly) (k : Int) (x : Nat) : Poly.pickVarToElim?.go k x p = pick (k, x) (block p) := by
    have one (k : Int) : ((k == 1 || k == -1) = true) = (k.natAbs = 1) := by
      simp only [Bool.or_eq_true, beq_iff_eq, eq_iff_iff]; omega
    induction p generalizing k x with
    | nil => rw [Poly.pickVarToElim?.go]; split <;> rfl
    | add l w p ih =>
      rw [Poly.pickVarToElim?.go]; simp only [one, block, pick]
      split
      · rfl
      · split <;> rw [ih]
  cases p with
  | nil => rfl
  | add k v p => simp only [Poly.pickVarToElim?, block, go]

/-- `is_sorted`: each two neighbours. -/
def isSorted : List Term → Bool
  | t :: u :: a => decide (u.2 < t.2) && isSorted (u :: a)
  | _ => true

theorem isSorted_right (p : Poly) : p.isSorted = isSorted (block p) := by
  have go (p : Poly) (k : Int) (x : Nat) : Poly.isSorted.go (some x) p = isSorted ((k, x) :: block p) := by
    induction p generalizing k x with
    | nil => rfl
    | add l w p ih => simp only [Poly.isSorted.go, block, isSorted, ih l w, gt_iff_lt]
  cases p with
  | nil => rfl
  | add k v p => simp only [Poly.isSorted, Poly.isSorted.go, block, go p k v]

theorem checkCoeffs_right (p : Poly) : p.checkCoeffs = (block p).all (·.1 != 0) := by
  induction p <;> simp_all [Poly.checkCoeffs, block]

theorem renameVars_right (p : Poly) (f : Lean.Meta.Grind.VarRename) : block (p.renameVars f) = (block p).map fun t => (t.1, f t.2) := by
  induction p <;> simp_all [Poly.renameVars, block]

/-- `block_of`: the terms of `coeff * e` behind `ts`. -/
def go (coeff : Int) (ts : List Term) : Expr → List Term
  | .zero => ts
  | .var v => ts ++ [(coeff, v)]
  | .add a b => go coeff (go coeff ts a) b
  | .sub a b => go (-coeff) (go coeff ts a) b
  | .natMul k a => if k = 0 then ts else go (coeff * k) ts a
  | .intMul k a => if k = 0 then ts else go (coeff * k) ts a
  | .neg a => go (-coeff) ts a

theorem toPoly'_right (e : Expr) : block e.toPoly' = go 1 [] e := by
  have h (e : Expr) (c : Int) (p : Poly) (ts : List Term) : ts ++ block (Expr.toPoly'.go c e p) = go c ts e ++ block p := by
    induction e generalizing c p ts with
    | zero => rfl
    | var v => simp [Expr.toPoly'.go, go, block]
    | add a b iha ihb => simp only [Expr.toPoly'.go, go, Function.comp_apply, iha, ihb]
    | sub a b iha ihb => simp only [Expr.toPoly'.go, go, Function.comp_apply, iha, ihb]
    | neg a ih => simp only [Expr.toPoly'.go, go, ih]
    | natMul k a ih => by_cases hk : k = 0 <;> simp [Expr.toPoly'.go, go, hk, ih]
    | intMul k a ih => by_cases hk : k = 0 <;> simp [Expr.toPoly'.go, go, hk, ih]
  simpa [block, Expr.toPoly'] using h e 1 .nil []

/-- With 1 for the other one's factor: `p.mul k |>.combine q`, as `applyEq?` has it. -/
theorem combineMultiples_one (p q : Poly) (k : Int) (fuel : Nat) (h : (block p).length + (block q).length ≤ fuel) :
    combineMultiples (block p) k (block q) 1 fuel = block ((p.mul k).combine q) := by
  rw [combineMultiples_right p q k 1 fuel h, mul_one]

/-! ## Rational numbers -/

/-- A rational number as `slean_base::rational::Rational` has it. -/
def parts (q : Rat) : Int × Nat := (q.num, q.den)

theorem parts_inj {a b : Rat} (h : parts a = parts b) : a = b := by
  simp only [parts, Prod.mk.injEq] at h; exact Rat.ext h.1 h.2

/-- `Integer::new`: a sign and an absolute value. -/
def signed (neg : Bool) (n : Nat) : Int := if neg then -n else n

/-- `by` and `over`: the absolute value times `n`, or by it. -/
theorem by_right (a : Int) (n : Nat) : signed (a < 0) (a.natAbs * n) = a * n := by
  simp only [signed, decide_eq_true_eq]; split
  · rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul, Int.neg_neg]
  · rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]

theorem over_right (a : Int) (n : Nat) : signed (a < 0) (a.natAbs / n) = a.tdiv n := by
  simp only [signed, decide_eq_true_eq]; split
  · obtain ⟨m, hm⟩ : ∃ m : Nat, a = -m := ⟨a.natAbs, by omega⟩
    subst hm; simp [Int.neg_tdiv]
  · obtain ⟨m, hm⟩ : ∃ m : Nat, a = m := ⟨a.natAbs, by omega⟩
    subst hm; simp

/-- `Rational::without` -/
def without (num : Int) (den g : Nat) : Int × Nat := if g = 1 then (num, den) else (num.tdiv g, den / g)

theorem maybeNormalize_right (num : Int) (den g : Nat) (h1 h2 h3 h4) :
    parts (Rat.maybeNormalize num den g h1 h2 h3 h4) = without num den g := by
  simp only [Rat.maybeNormalize, without]
  split <;> simp only [parts, Int.divExact_eq_tdiv, Nat.divExact_eq_div]

/-- `Rational::new` -/
def new (num : Int) (den : Nat) : Int × Nat := if den = 0 then (0, 1) else without num den (num.natAbs.gcd den)

theorem new_right (num : Int) (den : Nat) : parts (mkRat num den) = new num den := by
  simp only [mkRat, new]; split
  · rfl
  · exact maybeNormalize_right ..

/-- `Rational::sum`, `op` one of `+` and `-` -/
def sum (op : Int → Int → Int) (a b : Int × Nat) : Int × Nat :=
  let g := a.2.gcd b.2
  if a.2 = 1 ∧ b.2 = 1 then (op a.1 b.1, 1)
  else if g = 1 then (op (a.1 * b.2) (b.1 * a.2), a.2 * b.2)
  else
    let (ad, bd) := (a.2 / g, b.2 / g)
    let num := op (a.1 * bd) (b.1 * ad)
    without num (ad * b.2) (num.natAbs.gcd g)

/-- (two integers: what follows gives the same) -/
theorem sum_of_integers (op : Int → Int → Int) (a b : Int × Nat) : sum op a b =
    if a.2.gcd b.2 = 1 then (op (a.1 * b.2) (b.1 * a.2), a.2 * b.2)
    else
      let (ad, bd) := (a.2 / a.2.gcd b.2, b.2 / a.2.gcd b.2)
      let num := op (a.1 * bd) (b.1 * ad)
      without num (ad * b.2) (num.natAbs.gcd (a.2.gcd b.2)) := by
  by_cases h : a.2 = 1 ∧ b.2 = 1
  · simp [sum, h.1, h.2]
  · simp only [sum, h, ite_false]

theorem add_right (a b : Rat) : parts (a + b) = sum (· + ·) (parts a) (parts b) := by
  show parts (Rat.add a b) = _
  rw [Rat.add, sum_of_integers]
  by_cases h : a.den.gcd b.den = 1
  · rw [ite_eq_left (show (parts a).2.gcd (parts b).2 = 1 from h)]; simp only [h, dite_true]; rfl
  · rw [ite_eq_right (show ¬ (parts a).2.gcd (parts b).2 = 1 from h)]; simp only [h, dite_false]; exact maybeNormalize_right ..

theorem sub_right (a b : Rat) : parts (a - b) = sum (· - ·) (parts a) (parts b) := by
  show parts (Rat.sub a b) = _
  rw [Rat.sub, sum_of_integers]
  by_cases h : a.den.gcd b.den = 1
  · rw [ite_eq_left (show (parts a).2.gcd (parts b).2 = 1 from h)]; simp only [h, dite_true]; rfl
  · rw [ite_eq_right (show ¬ (parts a).2.gcd (parts b).2 = 1 from h)]; simp only [h, dite_false]; exact maybeNormalize_right ..

/-- `Rational::times` -/
def times (a b : Int × Nat) : Int × Nat :=
  if a.2 = 1 ∧ b.2 = 1 then (a.1 * b.1, 1)
  else
    let (g1, g2) := (a.1.natAbs.gcd b.2, b.1.natAbs.gcd a.2)
    (a.1.tdiv g1 * b.1.tdiv g2, a.2 / g2 * (b.2 / g1))

theorem ratMul_right (a b : Rat) : parts (a * b) = times (parts a) (parts b) := by
  show parts (Rat.mul a b) = _
  rw [Rat.mul]; simp only [times, parts, Int.divExact_eq_tdiv, Nat.divExact_eq_div]
  by_cases h : a.den = 1 ∧ b.den = 1
  · simp [h.1, h.2]
  · simp only [h, ite_false]

/-- `Rational::inverse` -/
def inverse (a : Int × Nat) : Int × Nat := if a.1 = 0 then a else (signed (a.1 < 0) a.2, a.1.natAbs)

theorem inv_right (a : Rat) : parts a⁻¹ = inverse (parts a) := by
  show parts (Rat.inv a) = _
  rw [Rat.inv, inverse]
  split
  · rename_i h; rw [ite_eq_right (show ¬ (parts a).1 = 0 by simp only [parts]; omega)]; simp [parts, signed, h]
  · split
    · rename_i h h'; rw [ite_eq_right (show ¬ (parts a).1 = 0 by simp only [parts]; omega)]; simp [parts, signed, h]
    · rw [ite_eq_left (show (parts a).1 = 0 by simp only [parts]; omega)]

theorem ratDiv_right (a b : Rat) : parts (a / b) = times (parts a) (inverse (parts b)) := by
  rw [Rat.div_def, ratMul_right, inv_right]

theorem neg_right (a : Rat) : parts (-a) = (-(parts a).1, (parts a).2) := rfl

theorem floor_right (a : Rat) : a.floor = if (parts a).2 = 1 then (parts a).1 else (parts a).1 / (parts a).2 := rfl

theorem ceil_right (a : Rat) : a.ceil = if (parts a).2 = 1 then (parts a).1 else (parts a).1 / (parts a).2 + 1 := rfl

/-- `Rational::is` -/
theorem is_right (q : Rat) (n : Int) : ((n : Rat) == q) = decide ((parts q).2 = 1 ∧ (parts q).1 = n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Rat.ext h.2.symm h.1.symm⟩

/-- `Rational::cmp`: the order of the signs (`compare a 0`, as a number), and where they're the same that of the products. -/
def cmp (a b : Int × Nat) : Ordering :=
  if a.1.sign ≠ b.1.sign ∨ a.1 = 0 then compare a.1.sign b.1.sign else compare (a.1 * b.2) (b.1 * a.2)

/-- (the signs say what the products say) -/
theorem compare_sign (x y : Int) (h : x.sign ≠ y.sign ∨ x = 0) : compare x.sign y.sign = compare x y := by
  rcases Int.lt_trichotomy x 0 with h1 | h1 | h1 <;> rcases Int.lt_trichotomy y 0 with h2 | h2 | h2 <;>
    first
    | (subst h1; subst h2; rfl)
    | (simp only [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h1, h2, Int.sign_zero] at h ⊢
       first
       | (exfalso; omega)
       | (rw [Int.compare_eq_lt.2 (by omega), Int.compare_eq_lt.2 (by omega)])
       | (rw [Int.compare_eq_gt.2 (by omega), Int.compare_eq_gt.2 (by omega)]))

theorem cmp_products (a b : Rat) : cmp (parts a) (parts b) = compare (a.num * b.den) (b.num * a.den) := by
  have sign (n : Int) (d : Nat) (hd : 0 < d) : (n * d).sign = n.sign := by
    rw [Int.sign_mul, Int.sign_eq_one_of_pos (Int.natCast_pos.2 hd), Int.mul_one]
  have ha := sign a.num b.den b.den_pos
  have hb := sign b.num a.den a.den_pos
  by_cases h : a.num.sign ≠ b.num.sign ∨ a.num = 0
  · rw [cmp, ite_eq_left (show (parts a).1.sign ≠ (parts b).1.sign ∨ (parts a).1 = 0 from h)]
    show compare a.num.sign b.num.sign = _
    rw [← ha, ← hb]
    refine compare_sign _ _ ?_
    rw [ha, hb]
    exact h.imp id fun h0 => by rw [h0, Int.zero_mul]
  · rw [cmp, ite_eq_right (show ¬ ((parts a).1.sign ≠ (parts b).1.sign ∨ (parts a).1 = 0) from h)]; rfl

theorem lt_right (a b : Rat) : a < b ↔ cmp (parts a) (parts b) = .lt := by
  rw [Rat.lt_iff, cmp_products, Int.compare_eq_lt]

theorem le_right (a b : Rat) : a ≤ b ↔ cmp (parts a) (parts b) ≠ .gt := by
  rw [Rat.le_iff, cmp_products, ne_eq, Int.compare_eq_gt, Int.not_lt]

/-! ## The search -/

/-- `eval`: what the terms are where `of` gives the variables' values, none where one has none. -/
def eval (of : Nat → Option Rat) : List Term → Rat → Option Rat
  | [], v => some v
  | (k, x) :: a, v => match of x with
    | some q => eval of a (v + k * q)
    | none => none

theorem eval_right (a : Lean.PersistentArray Rat) (p : Poly) (v : Rat) :
    Poly.eval?.go a v p = eval (fun x => if _ : x < a.size then some a[x] else none) (block p) v := by
  induction p generalizing v with
  | nil => rfl
  | add k x p ih =>
    rw [Poly.eval?.go, block, eval]
    by_cases hx : x < a.size <;> simp [hx, ih]

/-- `bound_of`: the bound that a lower one sets, `v / -k`, is `-v / k`, as that of an upper one is. -/
theorem lower_as_upper (v k : Rat) : v / -k = -v / k := by
  have h : (-k)⁻¹ = -k⁻¹ := by
    apply parts_inj; rw [inv_right, neg_right, neg_right, inv_right, inverse, inverse]
    rcases Int.lt_trichotomy (parts k).1 0 with h | h | h
    · rw [ite_eq_right (by simp only; omega), ite_eq_right (by omega)]
      simp [signed, h, Int.not_lt.2 (Int.le_of_lt h)]
    · simp [h]
    · rw [ite_eq_right (by simp only; omega), ite_eq_right (by omega)]
      simp [signed, h, Int.not_lt.2 (Int.le_of_lt h)]
  rw [Rat.div_def, Rat.div_def, h, Rat.mul_neg, Rat.neg_mul]

/-- `rational_between`: the middle. -/
theorem middle_right (a b : Rat) : (a + b) / 2 = (a + b) * mkRat 1 2 := by
  rw [Rat.div_def, Rat.mkRat_eq_div, Rat.div_def]; simp

end LinarithPolynomials

#print axioms LinarithPolynomials.block_inj
#print axioms LinarithPolynomials.beq_right
#print axioms LinarithPolynomials.coeff_right
#print axioms LinarithPolynomials.insert_right
#print axioms LinarithPolynomials.insertTurned_reverse
#print axioms LinarithPolynomials.norm_right
#print axioms LinarithPolynomials.insert_by_turning
#print axioms LinarithPolynomials.append_right
#print axioms LinarithPolynomials.mul'_right
#print axioms LinarithPolynomials.mul_right
#print axioms LinarithPolynomials.times_right
#print axioms LinarithPolynomials.combineMultiples_right
#print axioms LinarithPolynomials.combine_right
#print axioms LinarithPolynomials.leadCoeff_right
#print axioms LinarithPolynomials.gcdCoeffs_right
#print axioms LinarithPolynomials.div_right
#print axioms LinarithPolynomials.pickVarToElim_right
#print axioms LinarithPolynomials.isSorted_right
#print axioms LinarithPolynomials.checkCoeffs_right
#print axioms LinarithPolynomials.renameVars_right
#print axioms LinarithPolynomials.toPoly'_right
#print axioms LinarithPolynomials.combineMultiples_one
#print axioms LinarithPolynomials.by_right
#print axioms LinarithPolynomials.over_right
#print axioms LinarithPolynomials.maybeNormalize_right
#print axioms LinarithPolynomials.new_right
#print axioms LinarithPolynomials.sum_of_integers
#print axioms LinarithPolynomials.add_right
#print axioms LinarithPolynomials.sub_right
#print axioms LinarithPolynomials.ratMul_right
#print axioms LinarithPolynomials.inv_right
#print axioms LinarithPolynomials.ratDiv_right
#print axioms LinarithPolynomials.neg_right
#print axioms LinarithPolynomials.floor_right
#print axioms LinarithPolynomials.ceil_right
#print axioms LinarithPolynomials.is_right
#print axioms LinarithPolynomials.compare_sign
#print axioms LinarithPolynomials.cmp_products
#print axioms LinarithPolynomials.lt_right
#print axioms LinarithPolynomials.le_right
#print axioms LinarithPolynomials.eval_right
#print axioms LinarithPolynomials.lower_as_upper
#print axioms LinarithPolynomials.middle_right

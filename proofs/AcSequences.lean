module
import all Lean.Meta.Tactic.Grind.AC.Seq
import all Init.Grind.AC

/-!
# `grind`'s sequences of variables: a block of numbers for a chain of objects (spec 027 FR81, spec 006 FR19)

`grind`'s solver for associative operators works on sequences of variables, `Lean.Grind.AC.Seq`: `var x`, or `cons x s`. slean has the
variables of one in a block (`engines/slean-base/src/ac.rs`). Here is proved, for each operation of the solver's and for all sequences,
that what slean's gives on the blocks of its arguments is the block of what Lean's own function gives on these: Lean's is unfolded here,
nothing is said about it. Two sequences with one block are one (`block_inj`), so what follows from the results is the same, too: which
equation is found, what it leaves, and which of two is the larger one.

* **For sequences in any order,** also where the solver has sorted ones only: a program can hand any to it.
* `union` stops after a number of steps as Lean's does (`unionFuel_right`), and then puts the rest one behind the other.
* `sort_right`: whatever sorts a block gives Lean's, since equal variables are the same. So the code can sort as it likes.
* **The solver ends as Lean's does:** `compare` puts any two in the same order (`compare_right`), and that order is a total one that stands
  when the same is put in front of both, or behind both (`compare_total`, `compare_concat`).

A variable is any number (`Nat`). The code has a block of words where all of them fit one and else a block of numbers, and each operation
is written once for both.

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `length_right` | `engines/slean-base/src/ac.rs` `Seq::length` | `11ec8a0d` |
| `isVar_right` | `engines/slean-base/src/ac.rs` `Seq::is_var` | `eea7e263` |
| `concat_right` | `engines/slean-base/src/ac.rs` `Seq::concat` | `5cc50230` |
| `inserted` | `engines/slean-base/src/ac.rs` `inserted` | `d98f7ce5` |
| `insert_right` | `engines/slean-base/src/ac.rs` `Seq::insert` | `857f34b1` |
| `sort_right` | `engines/slean-base/src/ac.rs` `Seq::sort` | `9fd7e12b` |
| `erase0` | `engines/slean-base/src/ac.rs` `Seq::erase0` | `e94fb364` |
| `dedup` | `engines/slean-base/src/ac.rs` `Seq::erase_dup` | `64696db2` |
| `union`, `last` | `engines/slean-base/src/ac.rs` `Seq::union_fuel` | `7dee9c14` |
| `union_right` | `engines/slean-base/src/ac.rs` `Seq::union` | `6fcb587d` |
| `contains_right` | `engines/slean-base/src/ac.rs` `Seq::contains` | `608eb28e` |
| `contains_right`, of 0 | `engines/slean-base/src/ac.rs` `Seq::has_neutral` | `a321566c` |
| `isSorted_right` | `engines/slean-base/src/ac.rs` `Seq::is_sorted` | `6fd52f70` |
| `noDuplicates` | `engines/slean-base/src/ac.rs` `Seq::no_adjacent_duplicates` | `e1a9b7a5` |
| `lex`, `compare_right` | `engines/slean-base/src/ac.rs` `Seq::compare` | `23cc8927` |
| `shares` | `engines/slean-base/src/ac.rs` `Seq::shares_var` | `6375a6af` |
| `subseq`, `findSubslice_eq` | `engines/slean-base/src/ac.rs` `Seq::subseq` | `1729fe54` |
| `kmpStep`, `kmpStep_max`, `MaxMatch.in_range` | `engines/slean-base/src/ac.rs` `kmp_step` | `42957410` |
| `kmpPrefix`, `kmpPrefix_valid` | `engines/slean-base/src/ac.rs` `kmp_prefix` | `05e1db5b` |
| `kmpPrefix`: where its table is | `engines/slean-base/src/ac.rs` `with_kmp_prefix` | `7933d580` |
| `findSubslice`, `findSubslice_eq`, `findSubslice_one` | `engines/slean-base/src/ac.rs` `find_subslice` | `ae07a93f` |
| `findOverlap`, `findOverlap_eq` | `engines/slean-base/src/ac.rs` `find_overlap` | `180f2dda` |
| `subset` | `engines/slean-base/src/ac.rs` `Seq::subset` | `98ff2f1f` |
| `superposeAc`, `three` | `engines/slean-base/src/ac.rs` `Seq::superpose_ac` | `ba3c24ac` |
| `superpose`, `findOverlap_eq` | `engines/slean-base/src/ac.rs` `Seq::superpose` | `35934627` |
-/


open Lean.Grind.AC

namespace AcSequences

/-- The variables of a sequence, as `slean_base::ac::Seq` has them: in one block, never an empty one. -/
def block : Seq → List Nat
  | .var x => [x]
  | .cons x s => x :: block s

theorem block_ne_nil (s : Seq) : block s ≠ [] := by cases s <;> simp [block]

/-- Two sequences with one block are the same, so the derived `==` on blocks is `==` on sequences. -/
theorem block_inj {s t : Seq} (h : block s = block t) : s = t := by
  induction s generalizing t with
  | var x => cases t with
    | var y => simpa [block] using h
    | cons y t => simp [block, block_ne_nil] at h
  | cons x s ih => cases t with
    | var y => simp [block, block_ne_nil] at h
    | cons y t => simp only [block, List.cons.injEq] at h; rw [h.1, ih h.2]

theorem beq_right (s t : Seq) : (s == t) = (block s == block t) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => h ▸ rfl, block_inj⟩

theorem length_right (s : Seq) : s.length = (block s).length := by
  induction s <;> simp_all [Seq.length, block]

theorem isVar_right (s : Seq) : s.isVar = ((block s).length == 1) := by
  cases s <;> simp [Seq.isVar, block, block_ne_nil]

/-! ## `concat`, `insert`, `sort`, `erase0`, `eraseDup` -/

theorem concat_right (s t : Seq) : block (s.concat t) = block s ++ block t := by
  induction s <;> simp_all [Seq.concat, block]

theorem append_right (s t : Seq) : block (s ++ t) = block s ++ block t := concat_right s t

theorem reverse_right (s : Seq) : block s.reverse = (block s).reverse := by
  have go (s t : Seq) : block (Seq.reverse.go s t) = (block s).reverse ++ block t := by
    induction s generalizing t <;> simp_all [Seq.reverse.go, block]
  cases s <;> simp only [Seq.reverse, go] <;> simp [block]

/-- `inserted`: `x` in front of the first one that's greater. -/
def inserted (x : Nat) (a : List Nat) : List Nat :=
  let i := (a.findIdx? (x < ·)).getD a.length
  a.take i ++ [x] ++ a.drop i

theorem inserted_cons (x y : Nat) (a : List Nat) :
    inserted x (y :: a) = if x < y then x :: y :: a else y :: inserted x a := by
  simp only [inserted, List.findIdx?_cons]
  by_cases h : x < y
  · simp [h]
  · cases a.findIdx? (x < ·) <;> simp [h]

theorem insert_right (x : Nat) (s : Seq) : block (s.insert x) = inserted x (block s) := by
  induction s with
  | var y => by_cases h : x < y <;> simp [Seq.insert, block, inserted_cons, h] <;> simp [inserted]
  | cons y s ih => by_cases h : x < y <;> simp [Seq.insert, block, inserted_cons, h, ih]

theorem inserted_perm (x : Nat) (a : List Nat) : (inserted x a).Perm (x :: a) := by
  induction a with
  | nil => simp [inserted]
  | cons y a ih => rw [inserted_cons]; split
                   · exact .refl _
                   · exact (ih.cons y).trans (.swap x y a)

theorem inserted_sorted (x : Nat) (a : List Nat) (h : a.Pairwise (· ≤ ·)) : (inserted x a).Pairwise (· ≤ ·) := by
  induction a with
  | nil => simp [inserted]
  | cons y a ih =>
    rw [inserted_cons]; rw [List.pairwise_cons] at h; split
    · rename_i hxy
      simp only [List.pairwise_cons, List.mem_cons]
      exact ⟨fun z hz => hz.elim (by omega) (fun hz => by have := h.1 z hz; omega), h⟩
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih h.2⟩
      have := (inserted_perm x a).mem_iff.1 hz
      rcases List.mem_cons.1 this with rfl | hz
      · omega
      · exact h.1 z hz

theorem sort'_right (s acc : Seq) (h : (block acc).Pairwise (· ≤ ·)) :
    (block (s.sort' acc)).Perm (block s ++ block acc) ∧ (block (s.sort' acc)).Pairwise (· ≤ ·) := by
  induction s generalizing acc with
  | var x => simp only [Seq.sort', insert_right, block]; exact ⟨inserted_perm .., inserted_sorted _ _ h⟩
  | cons x s ih =>
    have hs := inserted_sorted x (block acc) h
    rw [← insert_right] at hs
    have := ih (acc.insert x) hs
    refine ⟨this.1.trans ?_, this.2⟩
    rw [insert_right]
    exact ((inserted_perm x (block acc)).append_left _).trans List.perm_middle

/-- `sort`: whatever sorts a block gives Lean's, for equal variables are the same. -/
theorem sort_right (s : Seq) (b : List Nat) (hp : b.Perm (block s)) (hs : b.Pairwise (· ≤ ·)) : block s.sort = b := by
  have : (block s.sort).Perm (block s) ∧ (block s.sort).Pairwise (· ≤ ·) := by
    cases s with
    | var x => simp [Seq.sort, block]
    | cons x s =>
      have := sort'_right s (.var x) (by simp [block])
      exact ⟨this.1.trans List.perm_append_comm, this.2⟩
  exact (this.1.trans hp.symm).eq_of_pairwise (fun a b _ _ => Nat.le_antisymm) this.2 hs

/-- `erase0`: the ones in front of the last that aren't 0, and the last one, if it isn't 0 or nothing else is left. -/
def erase0 (a : List Nat) : List Nat :=
  let (last, left) := (a.getLastD 0, a.dropLast.filter (· != 0))
  if last != 0 || left.isEmpty then left ++ [last] else left

theorem erase0_append (a : List Nat) (l : Nat) :
    erase0 (a ++ [l]) = if l != 0 || (a.filter (· != 0)).isEmpty then a.filter (· != 0) ++ [l] else a.filter (· != 0) := by
  simp [erase0]

theorem erase0_right (s : Seq) : block s.erase0 = erase0 (block s) := by
  induction s with
  | var x => simp [Seq.erase0, block, erase0]
  | cons x s ih =>
    obtain ⟨a, l, h⟩ : ∃ a l, block s = a ++ [l] :=
      ⟨_, _, (List.dropLast_concat_getLast (block_ne_nil s)).symm⟩
    have hz : (s.erase0 == Seq.var 0) = (block s.erase0 == [0]) := by rw [beq_right]; rfl
    rw [show block (.cons x s) = (x :: a) ++ [l] by simp [block, h], erase0_append]
    rw [h, erase0_append] at ih
    simp only [Seq.erase0, hz]
    rw [List.filter_cons]
    have hmem : ∀ y ∈ a.filter (· != 0), y ≠ 0 := by simp
    generalize a.filter (· != 0) = r at *
    by_cases hx : x = 0
    · simp only [hx, beq_self_eq_true, ite_true, ih, bne_self_eq_false, Bool.false_eq_true, ite_false]
    · have hx' : (x == 0) = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq, hx, not_false_eq_true, ite_true]
      by_cases hl : l = 0
      · subst hl
        cases r with
        | nil => simp_all [block]
        | cons y r =>
          have hy := hmem y (by simp)
          simp only [bne_self_eq_false, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, ite_false] at ih ⊢
          rw [ih]; simp [hy, block, ih]
      · have hl' : (l != 0) = true := by simpa using hl
        simp only [hl', Bool.true_or, ite_true] at ih ⊢
        rw [ih]
        cases r with
        | nil => simp [hl, block, ih]
        | cons y r => simp [block, ih]

/-- `Vec::dedup`: of neighbours that are the same, one. -/
def dedup : List Nat → List Nat
  | x :: y :: a => if x = y then dedup (y :: a) else x :: dedup (y :: a)
  | a => a

theorem dedup_head (x : Nat) (a : List Nat) : ∃ b, dedup (x :: a) = x :: b := by
  induction a generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons y a ih => simp only [dedup]; split
                   · rename_i h; exact h ▸ ih y
                   · exact ⟨_, rfl⟩

theorem eraseDup_right (s : Seq) : block s.eraseDup = dedup (block s) := by
  induction s with
  | var x => simp [Seq.eraseDup, block, dedup]
  | cons x s ih =>
    obtain ⟨y, a, hy⟩ : ∃ y a, block s = y :: a := by cases s <;> simp [block]
    obtain ⟨b, hb⟩ := dedup_head y a
    simp only [Seq.eraseDup, block, hy, dedup] at ih ⊢
    rw [hb] at ih ⊢
    cases hs : s.eraseDup with
    | var z => simp only [hs, block, List.cons.injEq] at ih; obtain ⟨rfl, rfl⟩ := ih
               by_cases h : x = z <;> simp [h, block]
    | cons z t => simp only [hs, block, List.cons.injEq] at ih; obtain ⟨rfl, rfl⟩ := ih
                  by_cases h : x = z <;> simp [h, block]

/-! ## `union` -/

/-- The last step of `union_fuel`, where one side has one variable left. -/
def last (a b : List Nat) : List Nat :=
  match a, b with
  | [x], b => inserted x b
  | a, [y] => inserted y a
  | _, _ => []

/-- `union_fuel`: `out` is what's done so far; one step more while it's shorter than the fuel and both have more than one left. -/
def union (fuel : Nat) (a b out : List Nat) : List Nat :=
  if h : 1 < a.length ∧ 1 < b.length ∧ out.length < fuel then
    if a.head (by grind) < b.head (by grind) then union fuel a.tail b (out ++ [a.head (by grind)])
    else union fuel a b.tail (out ++ [b.head (by grind)])
  else if fuel ≤ out.length then out ++ (a ++ b)
  else out ++ last a b
termination_by a.length + b.length
decreasing_by all_goals grind

theorem unionFuel_right (n : Nat) (s t : Seq) (out : List Nat) :
    union (out.length + n) (block s) (block t) out = out ++ block (s.unionFuel n t) := by
  induction n generalizing s t out with
  | zero => rw [union]; simp [Seq.unionFuel, concat_right]
  | succ n ih =>
    have hn : ¬ out.length + (n + 1) ≤ out.length := by omega
    rw [union]
    cases s with
    | var x => cases t with
      | var y => by_cases h : x < y <;> simp [Seq.unionFuel, block, last, hn, h, inserted_cons] <;> simp [inserted]
      | cons y t => simp [Seq.unionFuel, block, last, hn, insert_right]
    | cons x s =>
      have hs := List.length_pos_iff.2 (block_ne_nil s)
      cases t with
      | var y =>
        obtain ⟨z, a, hz⟩ : ∃ z a, block s = z :: a := by cases s <;> simp [block]
        simp [Seq.unionFuel, block, last, hn, insert_right, hz]
      | cons y t =>
        have ht := List.length_pos_iff.2 (block_ne_nil t)
        have hc : 1 < (block (Seq.cons x s)).length ∧ 1 < (block (Seq.cons y t)).length ∧ out.length < out.length + (n + 1) := by
          simp only [block, List.length_cons]; omega
        rw [dite_eq_left hc]
        by_cases h : x < y
        · have := ih s (.cons y t) (out ++ [x])
          simp only [List.length_append, List.length_singleton] at this
          simp only [block, List.head_cons, List.tail_cons, h, ite_true, Seq.unionFuel, Nat.blt_eq]
          rw [show out.length + (n + 1) = out.length + 1 + n by omega]
          simpa [block] using this
        · have := ih (.cons x s) t (out ++ [y])
          simp only [List.length_append, List.length_singleton] at this
          simp only [block, List.head_cons, List.tail_cons, h, ite_false, Seq.unionFuel, Nat.blt_eq]
          rw [show out.length + (n + 1) = out.length + 1 + n by omega]
          simpa [block] using this

theorem union_right (s t : Seq) : union hugeFuel (block s) (block t) [] = block (s.union t) := by
  simpa [Seq.union] using unionFuel_right hugeFuel s t []

/-! ## What's asked of one or two -/

theorem contains_right (x : Nat) (s : Seq) : s.contains x = (block s).contains x := by
  induction s with
  | var y => rw [Seq.contains, block, List.contains_cons, List.contains_nil, Bool.or_false]
  | cons y s ih => rw [Seq.contains, block, List.contains_cons, ih]

theorem isSorted_right (s : Seq) : s.isSorted = true ↔ (block s).Pairwise (· ≤ ·) := by
  have go (x : Nat) (s : Seq) : Seq.isSorted.go x s = true ↔ (x :: block s).Pairwise (· ≤ ·) := by
    induction s generalizing x with
    | var y => simp [Seq.isSorted.go, block]
    | cons y s ih =>
      simp only [Seq.isSorted.go, block, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons, List.mem_cons]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨fun z hz => hz.elim (· ▸ h) (fun hz => Nat.le_trans h (h1 z hz)), h1, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h y (.inl rfl), h1, h2⟩
  cases s with
  | var x => simp [Seq.isSorted, block]
  | cons x s => exact go x s

/-- `no_adjacent_duplicates` -/
def noDuplicates : List Nat → Bool
  | x :: y :: a => x != y && noDuplicates (y :: a)
  | _ => true

theorem noAdjacentDuplicates_right (s : Seq) : s.noAdjacentDuplicates = noDuplicates (block s) := by
  have go (x : Nat) (s : Seq) : Seq.noAdjacentDuplicates.go x s = noDuplicates (x :: block s) := by
    induction s generalizing x <;> simp_all [Seq.noAdjacentDuplicates.go, block, noDuplicates]
  cases s <;> simp [Seq.noAdjacentDuplicates, block, noDuplicates, go]

/-- Variable by variable, of two that are as long. -/
def lex : List Nat → List Nat → Ordering
  | x :: a, y :: b => (compare x y).then (lex a b)
  | _, _ => .eq

/-- `compare`: the shorter one first, then variable by variable. -/
theorem compare_right (s t : Seq) :
    s.compare t = (compare (block s).length (block t).length).then (lex (block s) (block t)) := by
  have go (s t : Seq) (h : (block s).length = (block t).length) : Seq.compare.lex s t = lex (block s) (block t) := by
    induction s generalizing t with
    | var x => cases t with
      | var y => simp [Seq.compare.lex, block, lex]
      | cons y t => simp [block, block_ne_nil] at h
    | cons x s ih => cases t with
      | var y => simp [block, block_ne_nil] at h
      | cons y t => simp only [Seq.compare.lex, block, lex]; rw [ih t (by simpa [block] using h)]
  simp only [Seq.compare, length_right]
  rcases Nat.lt_trichotomy (block s).length (block t).length with h | h | h
  · simp [h, Nat.compare_eq_lt.2 h]
  · simp [h, go s t h]
  · simp [h, Nat.not_lt.2 (Nat.le_of_lt h), Nat.compare_eq_gt.2 h]

/-- What's left of a block where Lean has none for an empty one. -/
def some? : List Nat → Option Seq
  | [] => none
  | x :: a => some (go x a)
where
  go (x : Nat) : List Nat → Seq
    | [] => .var x
    | y :: a => .cons x (go y a)

theorem some?_block (s : Seq) : some? (block s) = some s := by
  have go (x : Nat) (s : Seq) : some?.go x (block s) = .cons x s := by
    induction s generalizing x <;> simp_all [some?.go, block]
  cases s <;> simp [some?, some?.go, block, go]

theorem block_some? {a : List Nat} {s : Seq} (h : some? a = some s) : block s = a := by
  have go (x : Nat) (a : List Nat) : block (some?.go x a) = x :: a := by
    induction a generalizing x <;> simp_all [some?.go, block]
  cases a with
  | nil => simp [some?] at h
  | cons x a => simp only [some?, Option.some.injEq] at h; rw [← h, go]

/-- What `s.startsWith t` says, of the blocks: what's behind `t` in `s`. -/
def rest? (a b : List Nat) : Option (List Nat) := if b <+: a then some (a.drop b.length) else none

theorem startsWith_right (s t : Seq) :
    (match s.startsWith t with | .false => none | .exact => some none | .prefix r => some (some r)) =
      (rest? (block s) (block t)).map some? := by
  induction t generalizing s with
  | var x => cases s with
    | var y => by_cases h : x = y <;> simp [Seq.startsWith, block, rest?, h, some?]
    | cons y s => by_cases h : x = y <;> simp [Seq.startsWith, block, rest?, h, some?_block]
  | cons x t ih => cases s with
    | var y => simp [Seq.startsWith, block, rest?, block_ne_nil]
    | cons y s =>
      by_cases h : x = y
      · subst h; simp only [Seq.startsWith, beq_self_eq_true, ite_true, ih s, block, rest?, List.cons_prefix_cons, true_and,
          List.length_cons, List.drop_succ_cons]
      · simp [Seq.startsWith, block, rest?, h]

/-- `subseq`: the first place in `b` from which on `a` stands there; what's in front of it, and behind. -/
def subseq (a b : List Nat) : Option (List Nat × List Nat) :=
  ((List.range (b.length + 1 - a.length)).find? fun i => a <+: b.drop i).map fun i => (b.take i, b.drop (i + a.length))

/-- The same, step by step: `front` is what was passed, the last one first. -/
def search (a front : List Nat) (b : List Nat) : Option (List Nat × List Nat) :=
  if a <+: b then some (front.reverse, b.drop a.length)
  else match b with
    | [] => none
    | x :: b => search a (x :: front) b

theorem search_eq (a front b : List Nat) :
    search a front b = ((List.range (b.length + 1 - a.length)).find? fun i => a <+: b.drop i).map
      fun i => (front.reverse ++ b.take i, b.drop (i + a.length)) := by
  induction b generalizing front with
  | nil => cases a <;> simp [search]
  | cons x b ih =>
    rw [search]
    by_cases h : a <+: x :: b
    · have := h.length_le
      rw [show (x :: b).length + 1 - a.length = (b.length + 1 - a.length) + 1 by simp at this ⊢; omega, List.range_succ_eq_map]
      simp [h]
    · simp only [h, ite_false, ih]
      by_cases hl : a.length ≤ b.length + 1
      · rw [show (x :: b).length + 1 - a.length = (b.length + 1 - a.length) + 1 by simp; omega, List.range_succ_eq_map]
        simp [h, List.find?_map, Function.comp_def, Nat.add_right_comm]
      · rw [show b.length + 1 - a.length = 0 by omega, show (x :: b).length + 1 - a.length = 0 by simp; omega]; rfl

theorem startsWith_cases (s t : Seq) :
    (s.startsWith t = .false ∧ ¬ block t <+: block s) ∨ (s.startsWith t = .exact ∧ block s = block t) ∨
      ∃ r, s.startsWith t = .prefix r ∧ block s = block t ++ block r := by
  have h := startsWith_right s t
  cases hs : s.startsWith t with
  | false => rw [hs] at h; simp only [rest?] at h; split at h
             · simp at h
             · exact .inl ⟨rfl, by assumption⟩
  | exact =>
    rw [hs] at h; simp only [rest?] at h; split at h
    · rename_i hp
      obtain ⟨r, hr⟩ := hp
      rw [← hr] at h; simp only [List.drop_left, Option.map_some, Option.some.injEq] at h
      cases r with
      | nil => exact .inr (.inl ⟨rfl, by simpa using hr.symm⟩)
      | cons => simp [some?] at h
    · simp at h
  | «prefix» r =>
    rw [hs] at h; simp only [rest?] at h; split at h
    · rename_i hp
      obtain ⟨q, hq⟩ := hp
      rw [← hq] at h; simp only [List.drop_left, Option.map_some, Option.some.injEq] at h
      exact .inr (.inr ⟨r, rfl, by rw [← hq, block_some? h.symm]⟩)
    · simp at h

theorem some?_reverse (s : Seq) : some? (block s).reverse = some s.reverse := by rw [← reverse_right, some?_block]

theorem not_prefix_nil (s : Seq) : ¬ block s <+: [] := by simp [block_ne_nil]

/-- What Lean's `SubseqResult` says: what's in front of it, and behind. -/
def asked : SubseqResult → Option (Option Seq × Option Seq)
  | .false => none
  | .exact => some (none, none)
  | .prefix s => some (none, some s)
  | .suffix p => some (some p, none)
  | .middle p s => some (some p, some s)

theorem subseq_right (s t : Seq) :
    asked (s.subseq t) = (subseq (block s) (block t)).map fun (p, r) => (some? p, some? r) := by
  have eq_one (x : Nat) : (s == .var x) = decide (block s <+: [x]) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, List.prefix_cons_iff]
    constructor
    · rintro rfl; exact .inr ⟨[], rfl, by simp⟩
    · rintro (h | ⟨r, h, hr⟩)
      · exact absurd h (block_ne_nil s)
      · exact block_inj (by rw [h, List.prefix_nil.1 hr]; rfl)
  have go (t acc : Seq) : asked (Seq.subseq.go s t acc) =
      (search (block s) (block acc) (block t)).map fun (p, r) => (some? p, some? r) := by
    induction t generalizing acc with
    | var x =>
      rw [Seq.subseq.go, eq_one, block, search]
      by_cases h : block s <+: [x]
      · have : block s = [x] := (List.prefix_cons_iff.1 h).elim (absurd · (block_ne_nil s))
          (fun ⟨r, h, hr⟩ => by rw [h, List.prefix_nil.1 hr])
        rw [this, ite_eq_left (by simp)]
        simp only [ite_true, List.prefix_refl, asked, Option.map_some, some?_reverse]
        simp [some?]
      · simp [h, asked, search, block_ne_nil]
    | cons x t ih =>
      rw [Seq.subseq.go, block, search.eq_def]
      rcases startsWith_cases (.cons x t) s with ⟨h, hn⟩ | ⟨h, he⟩ | ⟨r, h, he⟩ <;> rw [block] at *
      · rw [h, ite_eq_right hn]; exact ih (.cons x acc)
      · rw [h, he]; simp [asked, some?_reverse, some?.eq_1]
      · rw [h, he]; simp [asked, some?_reverse, some?_block]
  rw [show subseq (block s) (block t) = search (block s) [] (block t) by rw [search_eq]; simp [subseq]]
  cases t with
  | var x =>
    rw [Seq.subseq, eq_one, block, search]
    by_cases h : block s <+: [x]
    · have : block s = [x] := (List.prefix_cons_iff.1 h).elim (absurd · (block_ne_nil s))
        (fun ⟨r, h, hr⟩ => by rw [h, List.prefix_nil.1 hr])
      simp [this, asked, some?]
    · simp [h, asked, search, block_ne_nil]
  | cons x t =>
    rw [Seq.subseq, block, search.eq_def]
    rcases startsWith_cases (.cons x t) s with ⟨h, hn⟩ | ⟨h, he⟩ | ⟨r, h, he⟩ <;> rw [block] at *
    · rw [h, ite_eq_right hn]; exact go t (.var x)
    · rw [h, he]; simp [asked, some?]
    · rw [h, he]; simp [asked, some?.eq_1, some?_block]

/-- `superpose`: for the first `i` from 1 on, before the end, from which on `a` is the beginning of `b`: `a` up to there, the rest of `a`, and
what `b` has behind that; none of them empty. -/
def superpose (a b : List Nat) : Option (Seq × Seq × Seq) :=
  ((List.range' 1 (a.length - 1)).find? fun i => a.drop i <+: b).bind fun i =>
    match some? (a.take i), some? (a.drop i), some? (b.drop (a.length - i)) with
    | some p, some c, some s => some (p, c, s)
    | _, _, _ => none

/-- The same, step by step: `front` is what was passed, the last one first. -/
def meet (front : List Nat) (b : List Nat) : List Nat → Option (Seq × Seq × Seq)
  | [] => none
  | x :: a =>
    if x :: a <+: b then
      match some? front.reverse, some? (x :: a), some? (b.drop (x :: a).length) with
      | some p, some c, some s => some (p, c, s)
      | _, _, _ => none
    else meet (x :: front) b a

theorem meet_eq (front b a : List Nat) :
    meet front b a = ((List.range a.length).find? fun i => a.drop i <+: b).bind fun i =>
      match some? (front.reverse ++ a.take i), some? (a.drop i), some? (b.drop (a.length - i)) with
      | some p, some c, some s => some (p, c, s)
      | _, _, _ => none := by
  induction a generalizing front with
  | nil => simp [meet]
  | cons x a ih =>
    rw [meet]
    by_cases h : x :: a <+: b
    · rw [ite_eq_left h, List.length_cons, List.range_succ_eq_map, List.find?_cons_of_pos (by simpa using h)]
      simp
    · rw [ite_eq_right h, ih, List.length_cons, List.range_succ_eq_map, List.find?_cons_of_neg (by simpa using h), List.find?_map]
      simp only [Function.comp_def, List.drop_succ_cons, Option.bind_map, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append, Nat.succ_eq_add_one, Nat.add_sub_add_right]

theorem superpose_right (s t : Seq) : s.superpose? t = superpose (block s) (block t) := by
  have go (s p : Seq) : Seq.superpose?.go s t p = meet (block p) (block t) (block s) := by
    induction s generalizing p with
    | var x =>
      rw [Seq.superpose?.go]
      rcases startsWith_cases t (.var x) with ⟨h, hn⟩ | ⟨h, he⟩ | ⟨r, h, he⟩ <;> rw [block] at *
      · rw [h, meet, ite_eq_right hn, meet]
      · rw [h, meet, he]; simp [some?]
      · rw [h, meet, he]; simp [some?_reverse, some?_block, some?.eq_2, some?.go]
    | cons x s ih =>
      rw [Seq.superpose?.go]
      rcases startsWith_cases t (.cons x s) with ⟨h, hn⟩ | ⟨h, he⟩ | ⟨r, h, he⟩
      · rw [h, block, meet, ite_eq_right (by simpa [block] using hn)]; exact ih (.cons x p)
      · rw [h, block, meet]; rw [block] at he; rw [he]; simp [some?.eq_1]
      · rw [h, block, meet]; rw [block] at he; rw [he, ite_eq_left (List.prefix_append ..), List.drop_left]
        rw [some?_reverse, some?_block, ← block, some?_block]
  cases s with
  | var x => simp [Seq.superpose?, superpose, block]
  | cons x s =>
    rw [Seq.superpose?, go, meet_eq, superpose]
    simp only [block, List.length_cons, Nat.add_sub_cancel, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [show List.range' 1 (block s).length = (List.range (block s).length).map (· + 1) by
      rw [List.range_eq_range']; simp only [Nat.add_comm _ 1]; rw [List.map_add_range'], List.find?_map]
    simp [Function.comp_def, Option.bind_map]

/-- `subset`: both sorted. `rest` is what's passed of `b`. -/
def subset : List Nat → List Nat → List Nat → Option (List Nat)
  | [], b, rest => some (rest ++ b)
  | _ :: _, [], _ => none
  | x :: a, y :: b, rest =>
    if x = y then subset a b rest else if x > y then subset (x :: a) b (rest ++ [y]) else none

/-- What Lean's `SubsetResult` says: what's left. -/
def left : SubsetResult → Option (Option Seq)
  | .false => none
  | .exact => some none
  | .strict s => some (some s)

theorem some?_append (s t : Seq) : some? (block s ++ block t) = some (s ++ t) := by rw [← append_right, some?_block]

theorem above {x y : Nat} (h : ¬ (x == y) = true) (h' : ¬ x < y) : x > y := by simp only [beq_iff_eq] at h; omega

theorem subset_one (x y : Nat) (a rest : List Nat) (h : a ≠ []) : subset (x :: a) [y] rest = none := by
  obtain ⟨z, a, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [subset]

theorem subset_right (s t : Seq) : left (s.subset t) = (subset (block s) (block t) []).map some? := by
  have go (s t acc : Seq) : left (Seq.subset.go s t acc) = (subset (block s) (block t) (block acc).reverse).map some? := by
    fun_induction Seq.subset.go s t acc with
    | case1 acc x y h => simp_all [left, block, subset, some?_reverse]
    | case2 acc x y h => simp_all [left, block, subset]
    | case3 acc x y t h => simp_all [left, block, subset, ← reverse_right, some?_append]
    | case4 acc x y t h h' => simp_all [left, block, subset, Nat.lt_asymm]
    | case5 acc x y t h h' ih =>
      have : x > y := above h h'
      simp_all [block, subset]
    | case6 acc x s y => simp [left, block, subset_one _ _ _ _ (block_ne_nil s)]
    | case7 acc x s y t h ih => simp_all [block, subset]
    | case8 acc x s y t h h' => simp_all [left, block, subset, Nat.lt_asymm]
    | case9 acc x s y t h h' ih =>
      have : x > y := above h h'
      simp_all [block, subset]
  fun_induction Seq.subset s t with
  | case1 x y h => simp_all [left, block, subset, some?.eq_1]
  | case2 x y h => simp_all [left, block, subset]
  | case3 x y t h => simp_all [left, block, subset, some?_block]
  | case4 x y t h h' => simp_all [left, block, subset, Nat.lt_asymm]
  | case5 x y t h h' =>
    have : x > y := above h h'
    simp_all [block, subset]
  | case6 x s y => simp [left, block, subset_one _ _ _ _ (block_ne_nil s)]
  | case7 x s y t h ih => simp_all [block, subset]
  | case8 x s y t h h' => simp_all [left, block, subset, Nat.lt_asymm]
  | case9 x s y t h h' =>
    have : x > y := above h h'
    simp_all [block, subset]

/-- `superpose_ac`: both sorted. What only `a` has, what both have, what only `b` has. -/
def superposeAc : List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat
  | x :: a, y :: b, r₁, c, r₂ =>
    if x = y then superposeAc a b r₁ (c ++ [x]) r₂ else if x < y then superposeAc a (y :: b) (r₁ ++ [x]) c r₂
    else superposeAc (x :: a) b r₁ c (r₂ ++ [y])
  | a, b, r₁, c, r₂ => (r₁ ++ a, c, r₂ ++ b)
termination_by a b => a.length + b.length

/-- `Some([of(&r1)?, of(&c)?, of(&r2)?])` -/
def three (r : List Nat × List Nat × List Nat) : Option (Seq × Seq × Seq) :=
  match some? r.1, some? r.2.1, some? r.2.2 with
  | some r₁, some c, some r₂ => some (r₁, c, r₂)
  | _, _, _ => none

theorem superposeAc_nil_left (b r₁ c r₂ : List Nat) : superposeAc [] b r₁ c r₂ = (r₁, c, r₂ ++ b) := by simp [superposeAc]
theorem superposeAc_nil_right (a r₁ c r₂ : List Nat) : superposeAc a [] r₁ c r₂ = (r₁ ++ a, c, r₂) := by simp [superposeAc]

/-- What Lean has gathered, the last one first. -/
def gathered (s : Option Seq) : List Nat := (s.map block).getD []

theorem gathered_push (s : Option Seq) (x : Nat) : (gathered (push s x)).reverse = (gathered s).reverse ++ [x] := by
  cases s <;> simp [gathered, push, block]

theorem rev_right (s : Option Seq) : rev s = some? (gathered s).reverse := by
  cases s with
  | none => simp [gathered, rev, some?]
  | some s => simp [gathered, rev, some?_reverse]

theorem app_right (s : Option Seq) (t : Seq) : app (rev s) t = some? ((gathered s).reverse ++ block t) := by
  cases s with
  | none => simp [gathered, rev, app, some?_block]
  | some s => simp [gathered, rev, app, ← reverse_right, some?_append]

theorem superposeAC_right (s t : Seq) : s.superposeAC? t = three (superposeAc (block s) (block t) [] [] []) := by
  have mk (r₁ c r₂ : Option Seq) (a b d : List Nat) (h₁ : r₁ = some? a) (h₂ : c = some? b) (h₃ : r₂ = some? d) :
      Seq.superposeAC?.mkResult r₁ c r₂ = three (a, b, d) := by
    subst h₁ h₂ h₃; simp only [Seq.superposeAC?.mkResult, three]; split <;> simp_all
  have go (s t : Seq) (r₁ c r₂ : Option Seq) : Seq.superposeAC?.go s t r₁ c r₂ =
      three (superposeAc (block s) (block t) (gathered r₁).reverse (gathered c).reverse (gathered r₂).reverse) := by
    fun_induction Seq.superposeAC?.go s t r₁ c r₂ with
    | case1 r₁ c r₂ x y h =>
      simp only [beq_iff_eq] at h; subst h
      simp only [block, superposeAc, ite_true, List.append_nil]
      exact mk _ _ _ _ _ _ (rev_right _) (by rw [rev_right, gathered_push]) (rev_right _)
    | case2 r₁ c r₂ x y h =>
      simp only [beq_iff_eq] at h
      by_cases h' : x < y
      · simp only [block, superposeAc, h, h', ite_true, ite_false]
        exact mk _ _ _ _ _ _ (by rw [rev_right, gathered_push]; simp) (rev_right _) (by rw [rev_right, gathered_push])
      · simp only [block, superposeAc, h, h', ite_false]
        exact mk _ _ _ _ _ _ (by rw [rev_right, gathered_push]) (rev_right _) (by rw [rev_right, gathered_push]; simp)
    | case3 r₁ c r₂ x y t h =>
      simp only [beq_iff_eq] at h; subst h
      simp only [block, superposeAc, ite_true, List.append_nil]
      exact mk _ _ _ _ _ _ (rev_right _) (by rw [rev_right, gathered_push]) (app_right ..)
    | case4 r₁ c r₂ x y t h h' =>
      simp only [beq_iff_eq] at h
      simp only [block, superposeAc, h, h', ite_true, ite_false, List.append_nil]
      exact mk _ _ _ _ _ _ (by rw [rev_right, gathered_push]) (rev_right _) (app_right ..)
    | case5 r₁ c r₂ x y t h h' ih =>
      simp only [beq_iff_eq] at h
      rw [ih, gathered_push]; simp only [block, superposeAc, h, h', ite_false]
    | case6 r₁ c r₂ x s y h =>
      simp only [beq_iff_eq] at h; subst h
      simp only [block, superposeAc, ite_true, superposeAc_nil_right]
      exact mk _ _ _ _ _ _ (app_right ..) (by rw [rev_right, gathered_push]) (rev_right _)
    | case7 r₁ c r₂ x s y h h' ih =>
      simp only [beq_iff_eq] at h
      rw [ih, gathered_push]; simp only [block, superposeAc, h, h', ite_true, ite_false]
    | case8 r₁ c r₂ x s y h h' =>
      simp only [beq_iff_eq] at h
      simp only [block, superposeAc, h, h', ite_false, superposeAc_nil_right]
      exact mk _ _ _ _ _ _ (app_right ..) (rev_right _) (by rw [rev_right, gathered_push])
    | case9 r₁ c r₂ x s y t h ih =>
      simp only [beq_iff_eq] at h; subst h
      rw [ih, gathered_push]; simp only [block, superposeAc, ite_true]
    | case10 r₁ c r₂ x s y t h h' ih =>
      simp only [beq_iff_eq] at h
      rw [ih, gathered_push]; simp only [block, superposeAc, h, h', ite_true, ite_false]
    | case11 r₁ c r₂ x s y t h h' ih =>
      simp only [beq_iff_eq] at h
      rw [ih, gathered_push]; simp only [block, superposeAc, h, h', ite_false]
  rw [Seq.superposeAC?, go]; rfl

/-- `shares_var`: both sorted; the last one of a sequence is held against all that's left of the other. -/
def shares : List Nat → List Nat → Bool
  | x :: a, y :: b =>
    if x = y then true
    else if x < y then if a.isEmpty then b.contains x else shares a (y :: b)
    else if b.isEmpty then a.contains y else shares (x :: a) b
  | _, _ => false
termination_by a b => a.length + b.length

theorem shares_one (x : Nat) (t : Seq) : shares [x] (block t) = (block t).contains x := by
  induction t with
  | var y =>
    rw [block, shares, List.contains_cons, List.contains_nil, Bool.or_false]
    by_cases h : x = y <;> simp [h]
  | cons y t ih =>
    rw [block, shares, List.contains_cons]
    by_cases h : x = y
    · simp [h]
    · by_cases h' : x < y <;> simp [h, h', block_ne_nil, ih]

theorem shares_one' (y : Nat) (s : Seq) : shares (block s) [y] = (block s).contains y := by
  induction s with
  | var x =>
    by_cases h : x = y
    · simp [block, shares, h]
    · simp [block, shares, h, Ne.symm h]
  | cons x s ih =>
    rw [block, shares, List.contains_cons]
    by_cases h : x = y
    · simp [h]
    · by_cases h' : x < y <;> simp [h, Ne.symm h, h', block_ne_nil, ih]

theorem sharesVar_right (s t : Seq) : s.sharesVar t = shares (block s) (block t) := by
  have one (x : Nat) (t : Seq) : (Seq.var x).sharesVar t = (block t).contains x := by
    induction t with
    | var y => rw [Seq.sharesVar, block, List.contains_cons, List.contains_nil, Bool.or_false]
    | cons y t ih => rw [Seq.sharesVar, ih, block, List.contains_cons]
  have one' (y : Nat) (s : Seq) : s.sharesVar (.var y) = (block s).contains y := by
    induction s with
    | var x => rw [Seq.sharesVar, block, List.contains_cons, List.contains_nil, Bool.or_false, Bool.beq_comm]
    | cons x s ih => rw [Seq.sharesVar, ih, block, List.contains_cons, Bool.beq_comm]
  induction s generalizing t with
  | var x => rw [one, block, shares_one]
  | cons x s ihs =>
    induction t with
    | var y => rw [one', show block (.var y) = [y] from rfl, shares_one']
    | cons y t iht =>
      rw [Seq.sharesVar, ihs, iht, block, block, shares]
      by_cases h : x = y
      · simp [h]
      · by_cases h' : x < y <;> simp [h, h', block_ne_nil]

/-! ## The order is a total one, and `concat` keeps it -/

theorem lex_eq (a b : List Nat) (h : a.length = b.length) : lex a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [lex]
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b => simp only [lex, Ordering.then_eq_eq, Nat.compare_eq_eq, List.cons.injEq, ih b (by simpa using h)]

theorem lex_swap (a b : List Nat) : (lex a b).swap = lex b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih => cases b with
    | nil => rfl
    | cons y b => simp only [lex, Ordering.swap_then, ih, Nat.compare_swap]

/-- Two sequences are as high only if they're one, and one of two others is the larger one, from both sides. -/
theorem compare_total (s t : Seq) : (s.compare t = .eq ↔ s = t) ∧ (s.compare t).swap = t.compare s := by
  constructor
  · rw [compare_right, Ordering.then_eq_eq, Nat.compare_eq_eq]
    exact ⟨fun ⟨h, h'⟩ => block_inj ((lex_eq _ _ h).1 h'), fun h => by subst h; exact ⟨rfl, (lex_eq _ _ rfl).2 rfl⟩⟩
  · rw [compare_right, compare_right, Ordering.swap_then, lex_swap, Nat.compare_swap]

theorem lex_append (p a b r : List Nat) (h : a.length = b.length) : lex (p ++ (a ++ r)) (p ++ (b ++ r)) = lex a b := by
  induction p with
  | cons x p ih => simp [lex, ih]
  | nil =>
    induction a generalizing b with
    | nil => cases b with
      | nil => have := (lex_eq r r rfl).2 rfl; simpa [lex] using this
      | cons => simp at h
    | cons x a ih => cases b with
      | nil => simp at h
      | cons y b => simp only [List.nil_append, List.cons_append, lex] at ih ⊢; rw [ih b (by simpa using h)]

/-- What's put in front of both, or behind both, leaves them in their order: so an equation's larger side stays the larger one wherever
the equation is used, and each step of the solver's makes something smaller. -/
theorem compare_concat (p s t r : Seq) :
    (p.concat (s.concat r)).compare (p.concat (t.concat r)) = s.compare t ∧ (p.concat s).compare (p.concat t) = s.compare t ∧
      (s.concat r).compare (t.concat r) = s.compare t := by
  simp only [compare_right, concat_right, List.length_append]
  have cmp (k a b : Nat) : compare (k + a) (k + b) = compare a b := by simp [compare, compareOfLessAndEq]
  have cmp' (k a b : Nat) : compare (a + k) (b + k) = compare a b := by simp [compare, compareOfLessAndEq]
  rcases Nat.lt_trichotomy (block s).length (block t).length with h | h | h
  · simp [cmp, cmp', Nat.compare_eq_lt.2 h]
  · refine ⟨?_, ?_, ?_⟩
    · rw [lex_append _ _ _ _ h, cmp, cmp']
    · have := lex_append (block p) _ _ [] h; simp only [List.append_nil] at this; rw [this, cmp]
    · have := lex_append [] _ _ (block r) h; simp only [List.nil_append] at this; rw [this, cmp']
  · simp [cmp, cmp', Nat.compare_eq_gt.2 h]

/-! ## Knuth-Morris-Pratt for `subseq` and `superpose` (`kmp_prefix`, `find_subslice`, `find_overlap`) -/

/-- `k` is the maximum length `≤ limit` (and `≤ p.length`) such that `p.take k` is a suffix of `s`. -/
def MaxMatch (p s : List Nat) (limit k : Nat) : Prop :=
  k ≤ limit ∧ k ≤ p.length ∧ p.take k <:+ s ∧
    ∀ b, b ≤ limit → b ≤ p.length → p.take b <:+ s → b ≤ k

/-- `pi` is a valid KMP prefix table for `p` on its first `pi.length` positions:
    for each `i < pi.length`, `pi[i]` is the maximum proper border length of `p.take (i + 1)`. -/
def ValidPi (p pi : List Nat) : Prop :=
  pi.length ≤ p.length ∧
    ∀ (i : Nat) (hi : i < pi.length),
      MaxMatch p ((p.take (i + 1)).drop 1) i pi[i]

theorem take_suffix_of_suffix_le {p s : List Nat} {b k : Nat}
    (hbk : b ≤ k) (hkp : k ≤ p.length) (hb : p.take b <:+ s) (hk : p.take k <:+ s) :
    p.take b <:+ p.take k := by
  obtain ⟨u, hu⟩ := hb
  obtain ⟨v, hv⟩ := hk
  have hlenb : (p.take b).length = b := List.length_take_of_le (Nat.le_trans hbk hkp)
  have hlenk : (p.take k).length = k := List.length_take_of_le hkp
  have h1 : u ++ p.take b = v ++ p.take k := hu.trans hv.symm
  have hlen : u.length + b = v.length + k := by
    have := congrArg List.length h1
    simp only [List.length_append, hlenb, hlenk] at this
    exact this
  have huv : v.length ≤ u.length := by omega
  have hdrop := congrArg (List.drop v.length) h1
  rw [List.drop_left] at hdrop
  rw [List.drop_append_of_le_length huv] at hdrop
  exact ⟨u.drop v.length, hdrop⟩

theorem take_succ_suffix_append_iff {p s : List Nat} {c x : Nat} (hc : c < p.length) :
    p.take (c + 1) <:+ s ++ [x] ↔ p[c] = x ∧ p.take c <:+ s := by
  rw [List.take_succ_eq_append_getElem hc]
  constructor
  · rintro ⟨u, hu⟩
    have h1 : (u ++ p.take c) ++ [p[c]] = s ++ [x] := by simpa [List.append_assoc] using hu
    have hrev := congrArg List.reverse h1
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    exact ⟨hrev.1, ⟨u, List.reverse_inj.mp (by rw [List.reverse_append]; exact hrev.2)⟩⟩
  · rintro ⟨hpx, ⟨u, hu⟩⟩
    exact ⟨u, by rw [← List.append_assoc, hu, hpx]⟩

theorem take_suffix_drop_one_iff {p : List Nat} {i b : Nat} (hb : b ≤ i) (hi : i < p.length) :
    p.take b <:+ (p.take (i + 1)).drop 1 ↔ p.take b <:+ p.take (i + 1) := by
  constructor
  · intro ⟨u, hu⟩
    have hne : p.take (i + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)] at this
    cases ht : p.take (i + 1) with
    | nil => exact absurd ht hne
    | cons a as =>
      rw [ht, List.drop_succ_cons, List.drop_zero] at hu
      exact ⟨a :: u, by simpa using congrArg (a :: ·) hu⟩
  · intro ⟨u, hu⟩
    have hlen : (p.take (i + 1)).length = i + 1 := List.length_take_of_le (Nat.succ_le_of_lt hi)
    have hlenb : (p.take b).length = b := List.length_take_of_le (by omega)
    have hu_len : u.length + b = i + 1 := by
      have := congrArg List.length hu
      rw [List.length_append, hlenb, hlen] at this
      exact this
    have hu_pos : 0 < u.length := by omega
    cases u with
    | nil => simp at hu_pos
    | cons a us =>
      exact ⟨us, by
        have := congrArg (List.drop 1) hu
        simpa using this⟩

/-- One step of the KMP transition (`while k > 0 && p[k] != x { k = pi[k - 1]; } if p[k] == x { k += 1; }`). -/
def kmpStep (p pi : List Nat) (x : Nat) (k : Nat) : Nat :=
  if h : k > 0 ∧ p[k]? ≠ some x then
    let k' := pi[k - 1]?.getD 0
    if k' < k then kmpStep p pi x k' else 0
  else
    if p[k]? == some x then k + 1 else 0
termination_by k

/-- Core KMP invariant: if `k` is the maximum match of `p` as a suffix of `s` (capped at `limit`),
    and `pi` is valid up to `k`, then `kmpStep p pi x k` is the maximum match of `p` as a suffix
    of `s ++ [x]` (capped at `limit + 1`). -/
theorem kmpStep_max {p pi s : List Nat} {limit : Nat} (x : Nat) (k : Nat)
    (hpi : ValidPi p pi) (hk_pi : k ≤ pi.length)
    (hmax : MaxMatch p s limit k) :
    MaxMatch p (s ++ [x]) (limit + 1) (kmpStep p pi x k) := by
  rcases hmax with ⟨hk_lim, hk_p, hk_suf, hk_best⟩
  rw [kmpStep]
  by_cases hcond : k > 0 ∧ p[k]? ≠ some x
  · rw [dite_eq_left hcond]
    obtain ⟨hk_pos, hne⟩ := hcond
    have hkm1 : k - 1 < pi.length := by omega
    have hget : pi[k - 1]?.getD 0 = pi[k - 1] := by simp [List.getElem?_eq_getElem hkm1]
    rw [hget]
    have hpi_k := hpi.2 (k - 1) hkm1
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hpi_k
    rcases hpi_k with ⟨hk'_lt, hk'_p, hk'_suf_drop, hk'_best⟩
    have hk'_lt_k : pi[k - 1] < k := by omega
    rw [ite_eq_left hk'_lt_k]
    have hkm1_p : k - 1 < p.length := by omega
    have hk'_suf_pk : p.take pi[k - 1] <:+ p.take k := by
      have h1 := (take_suffix_drop_one_iff (i := k - 1) (b := pi[k - 1]) (by omega) hkm1_p).mp
      rw [hk_eq] at h1
      exact h1 hk'_suf_drop
    have hk'_suf_s : p.take pi[k - 1] <:+ s := hk'_suf_pk.trans hk_suf
    have hmax' : MaxMatch p s (k - 1) pi[k - 1] := by
      refine ⟨by omega, hk'_p, hk'_suf_s, ?_⟩
      intro b hbl hbp hbs
      have hbk : b ≤ k := by omega
      have hb_pk : p.take b <:+ p.take k := take_suffix_of_suffix_le hbk hk_p hbs hk_suf
      have hb_drop : p.take b <:+ (p.take k).drop 1 := by
        have h1 := (take_suffix_drop_one_iff (i := k - 1) (b := b) hbl hkm1_p).mpr
        rw [hk_eq] at h1
        exact h1 hb_pk
      exact hk'_best b hbl hbp hb_drop
    have hres := kmpStep_max (limit := k - 1) x pi[k - 1] hpi (by omega) hmax'
    rcases hres with ⟨hr_lim, hr_p, hr_suf, hr_best⟩
    refine ⟨by omega, hr_p, hr_suf, ?_⟩
    intro b hbl hbp hbs
    cases b with
    | zero => omega
    | succ c =>
      have hc_lt : c < p.length := by omega
      have ⟨hpx, hcs⟩ := (take_succ_suffix_append_iff hc_lt).mp hbs
      have hc_le_k : c ≤ k := hk_best c (by omega) (by omega) hcs
      have hc_ne_k : c ≠ k := by
        intro hck
        subst hck
        exact hne (by rw [List.getElem?_eq_getElem hc_lt, hpx])
      exact hr_best (c + 1) (by omega) hbp hbs
  · rw [dite_eq_right hcond]
    by_cases heq : p[k]? = some x
    · have hbeq : (p[k]? == some x) = true := by simp [heq]
      rw [ite_eq_left hbeq]
      have hk_lt : k < p.length := by
        cases h : decide (k < p.length) with
        | true => exact of_decide_eq_true h
        | false =>
          have hge : p.length ≤ k := by simp at h; omega
          rw [List.getElem?_eq_none hge] at heq
          cases heq
      have hpk : p[k] = x := by
        rw [List.getElem?_eq_getElem hk_lt] at heq
        exact Option.some.inj heq
      refine ⟨by omega, by omega, (take_succ_suffix_append_iff hk_lt).mpr ⟨hpk, hk_suf⟩, ?_⟩
      intro b hbl hbp hbs
      cases b with
      | zero => omega
      | succ c =>
        have ⟨_, hcs⟩ := (take_succ_suffix_append_iff (by omega)).mp hbs
        have := hk_best c (by omega) (by omega) hcs
        omega
    · have hbeq : (p[k]? == some x) = false := by simp [heq]
      rw [ite_eq_right (by simp [hbeq])]
      have hk0 : k = 0 := by
        by_cases h : k > 0
        · exact absurd ⟨h, heq⟩ hcond
        · omega
      refine ⟨by omega, by omega, by simp, ?_⟩
      intro b hbl hbp hbs
      cases b with
      | zero => omega
      | succ c =>
        have hc_lt : c < p.length := by omega
        have ⟨hpx, hcs⟩ := (take_succ_suffix_append_iff hc_lt).mp hbs
        have hc_le : c ≤ 0 := hk0 ▸ hk_best c (by omega) (by omega) hcs
        have hc0 : c = 0 := by omega
        subst hc0; subst hk0
        exact absurd (by rw [List.getElem?_eq_getElem hc_lt, hpx]) heq
termination_by k

/-- Building `pi` iteratively (`kmp_prefix`). -/
def kmpPrefixAux (p : List Nat) (pi : List Nat) (k : Nat) : List Nat → List Nat
  | [] => pi
  | x :: rest =>
    let k' := kmpStep p pi x k
    kmpPrefixAux p (pi ++ [k']) k' rest

def kmpPrefix (p : List Nat) : List Nat :=
  match p with
  | [] => []
  | _ :: rest => kmpPrefixAux p [0] 0 rest

theorem validPi_append {p pi : List Nat} {k' : Nat}
    (hpi : ValidPi p pi) (hlen : pi.length < p.length)
    (hmax : MaxMatch p ((p.take (pi.length + 1)).drop 1) pi.length k') :
    ValidPi p (pi ++ [k']) := by
  refine ⟨by simp; omega, ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < pi.length
  · rw [List.getElem_append_left hlt]
    exact hpi.2 i hlt
  · have hieq : i = pi.length := by omega
    subst hieq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hmax

theorem kmpPrefixAux_spec (p pi : List Nat) (k : Nat) (rest : List Nat)
    (hpi : ValidPi p pi) (hpos : 0 < pi.length)
    (hrest : rest = p.drop pi.length)
    (hk : MaxMatch p ((p.take pi.length).drop 1) (pi.length - 1) k) :
    ValidPi p (kmpPrefixAux p pi k rest) ∧ (kmpPrefixAux p pi k rest).length = p.length := by
  induction rest generalizing pi k with
  | nil =>
    have hge : p.length ≤ pi.length := by
      have := congrArg List.length hrest
      simp at this; omega
    have heq : pi.length = p.length := Nat.le_antisymm hpi.1 hge
    exact ⟨hpi, heq⟩
  | cons x xs ih =>
    have hlt : pi.length < p.length := by
      cases h : decide (pi.length < p.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have hge : p.length ≤ pi.length := by simp at h; omega
        rw [List.drop_eq_nil_of_le hge] at hrest
        cases hrest
    have hpx : p[pi.length] = x := by
      have := List.drop_eq_getElem_cons hlt
      rw [← hrest] at this
      exact (List.cons.inj this).1.symm
    have hxs : xs = p.drop (pi.length + 1) := by
      have := List.drop_eq_getElem_cons hlt
      rw [← hrest] at this
      exact (List.cons.inj this).2
    have hdrop_succ : (p.take (pi.length + 1)).drop 1 = (p.take pi.length).drop 1 ++ [x] := by
      rw [List.take_succ_eq_append_getElem hlt, hpx]
      have hle : 1 ≤ (p.take pi.length).length := by
        rw [List.length_take_of_le (Nat.le_of_lt hlt)]; omega
      rw [List.drop_append_of_le_length hle]
    have hstep := kmpStep_max x k hpi (by have := hk.1; omega) hk
    rw [show pi.length - 1 + 1 = pi.length by omega, ← hdrop_succ] at hstep
    have hpi' := validPi_append hpi hlt hstep
    have hk' : MaxMatch p ((p.take (pi ++ [kmpStep p pi x k]).length).drop 1)
        ((pi ++ [kmpStep p pi x k]).length - 1) (kmpStep p pi x k) := by
      simpa using hstep
    exact ih (pi ++ [kmpStep p pi x k]) (kmpStep p pi x k) hpi' (by simp) (by simpa using hxs) hk'

/-- `kmp_prefix` produces a valid prefix table of length `p.length`. -/
theorem kmpPrefix_valid (p : List Nat) :
    ValidPi p (kmpPrefix p) ∧ (kmpPrefix p).length = p.length := by
  cases p with
  | nil => exact ⟨⟨by simp [kmpPrefix], fun _ h => by simp [kmpPrefix] at h⟩, rfl⟩
  | cons a rest =>
    unfold kmpPrefix
    apply kmpPrefixAux_spec (a :: rest) [0] 0 rest
    · refine ⟨by simp, ?_⟩
      intro i hi
      simp at hi; subst hi
      exact ⟨by simp, by simp, by simp, fun b hb _ _ => by omega⟩
    · simp
    · simp
    · exact ⟨by simp, by simp, by simp, fun b hb _ _ => by omega⟩

/-- KMP search loop (`find_subslice`). -/
def kmpSearchAux (needle pi : List Nat) (j k : Nat) : List Nat → Option Nat
  | [] => none
  | x :: rest =>
    let k' := kmpStep needle pi x k
    if k' == needle.length then some (j + 1 - needle.length)
    else kmpSearchAux needle pi (j + 1) k' rest

def findSubslice (needle hay : List Nat) : Option Nat :=
  if needle.isEmpty then some 0
  else if needle.length > hay.length then none
  else kmpSearchAux needle (kmpPrefix needle) 0 0 hay

theorem suffix_take_iff_prefix_drop {a b : List Nat} {j : Nat}
    (hle : a.length ≤ j + 1) (hj : j < b.length) :
    a <:+ b.take (j + 1) ↔ a <+: b.drop (j + 1 - a.length) := by
  have hlen : (b.take (j + 1)).length = j + 1 := List.length_take_of_le (Nat.succ_le_of_lt hj)
  constructor
  · rintro ⟨u, hu⟩
    have hulen : u.length = j + 1 - a.length := by
      have := congrArg List.length hu
      rw [List.length_append, hlen] at this; omega
    have hsplit : b = u ++ a ++ b.drop (j + 1) := by
      conv => lhs; rw [← List.take_append_drop (j + 1) b, ← hu]
    refine ⟨b.drop (j + 1), ?_⟩
    conv => rhs; rw [hsplit]
    rw [List.append_assoc, ← hulen, List.drop_left]
  · rintro ⟨v, hv⟩
    have h1 : b.take (j + 1 - a.length) ++ a ++ v = b := by
      rw [List.append_assoc, hv, List.take_append_drop]
    refine ⟨b.take (j + 1 - a.length), ?_⟩
    have htake := congrArg (List.take (j + 1)) h1
    have hl1 : (b.take (j + 1 - a.length) ++ a).length = j + 1 := by
      rw [List.length_append, List.length_take_of_le (by omega)]; omega
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at htake
    exact htake

/-- For a pattern of one variable `find_subslice` asks for its first place. -/
theorem findSubslice_one (x : Nat) (b : List Nat) :
    b.findIdx? (· == x) = (List.range (b.length + 1 - [x].length)).find? (fun i => [x] <+: b.drop i) := by
  induction b with
  | nil => simp
  | cons y b ih =>
    rw [List.findIdx?_cons, show (y :: b).length + 1 - [x].length = (b.length + 1 - [x].length) + 1 by simp, List.range_succ_eq_map]
    by_cases h : y = x
    · simp [h]
    · have h' : ¬ x = y := fun e => h e.symm
      simp only [beq_iff_eq, h, ite_false, ih, List.find?_cons, List.drop_zero, List.cons_prefix_cons, h', false_and, decide_false,
        List.find?_map]
      simp [Function.comp_def]

/-- No more variables have matched than were read. So `p[k]` in `kmp_step` stands before the end of `p`, where `kmpStep` has `p[k]?`: the
table's `k` is below the variable it asks for, a search stops at a whole match, and an overlap's text is as long as its pattern. -/
theorem MaxMatch.in_range {p s : List Nat} {limit k : Nat} (h : MaxMatch p s limit k) : k ≤ s.length := by
  have := h.2.2.1.length_le
  rwa [List.length_take_of_le h.2.1] at this

theorem range_split {n idx : Nat} (hlt : idx < n) :
    List.range n = List.range idx ++ [idx] ++ (List.range (n - idx - 1)).map (idx + 1 + ·) := by
  have h1 : n = idx + 1 + (n - idx - 1) := by omega
  conv => lhs; rw [h1, List.range_add, List.range_succ]

theorem kmpSearchAux_spec (needle pi hay : List Nat) (j k : Nat) (rest : List Nat)
    (hne : needle ≠ [])
    (hpi : ValidPi needle pi) (hpilen : pi.length = needle.length)
    (hrest : rest = hay.drop j) (hj : j ≤ hay.length)
    (hk : MaxMatch needle (hay.take j) needle.length k)
    (hnone : ∀ i, i + needle.length ≤ j → ¬ needle <+: hay.drop i) :
    kmpSearchAux needle pi j k rest =
      (List.range (hay.length + 1 - needle.length)).find? (fun i => needle <+: hay.drop i) := by
  induction rest generalizing j k with
  | nil =>
    have hge : hay.length ≤ j := by
      have := congrArg List.length hrest
      simp at this; omega
    have hjeq : j = hay.length := Nat.le_antisymm hj hge
    subst hjeq
    unfold kmpSearchAux
    symm
    rw [List.find?_eq_none]
    intro i hi
    rw [List.mem_range] at hi
    have hle : i + needle.length ≤ hay.length := by
      have hpos : 0 < needle.length := List.length_pos_iff.mpr hne
      omega
    simp [hnone i hle]
  | cons x xs ih =>
    have hj_lt : j < hay.length := by
      cases h : decide (j < hay.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have hge : hay.length ≤ j := by simp at h; omega
        rw [List.drop_eq_nil_of_le hge] at hrest
        cases hrest
    have hx : hay[j] = x := by
      have := List.drop_eq_getElem_cons hj_lt
      rw [← hrest] at this
      exact (List.cons.inj this).1.symm
    have hxs : xs = hay.drop (j + 1) := by
      have := List.drop_eq_getElem_cons hj_lt
      rw [← hrest] at this
      exact (List.cons.inj this).2
    have htake : hay.take (j + 1) = hay.take j ++ [x] := by
      rw [List.take_succ_eq_append_getElem hj_lt, hx]
    have hstep := kmpStep_max x k hpi (by have := hk.2.1; omega) hk
    rw [← htake] at hstep
    have hstep' : MaxMatch needle (hay.take (j + 1)) needle.length (kmpStep needle pi x k) :=
      ⟨hstep.2.1, hstep.2.1, hstep.2.2.1, fun b _ hbp hbs => hstep.2.2.2 b (by omega) hbp hbs⟩
    unfold kmpSearchAux
    by_cases hhit : kmpStep needle pi x k = needle.length
    · rw [ite_eq_left (by simp [hhit])]
      have hsuf : needle <:+ hay.take (j + 1) := by
        have := hstep'.2.2.1
        rw [hhit, List.take_length] at this
        exact this
      have hlen_le : needle.length ≤ j + 1 := by
        have h1 := hsuf.length_le
        rw [List.length_take_of_le (Nat.succ_le_of_lt hj_lt)] at h1
        exact h1
      have hpref : needle <+: hay.drop (j + 1 - needle.length) :=
        (suffix_take_iff_prefix_drop hlen_le hj_lt).mp hsuf
      symm
      rw [List.find?_eq_some_iff_append]
      have hidx_lt : j + 1 - needle.length < hay.length + 1 - needle.length := by omega
      refine ⟨by simpa using hpref, List.range (j + 1 - needle.length),
        (List.range (hay.length + 1 - needle.length - (j + 1 - needle.length) - 1)).map
          (j + 1 - needle.length + 1 + ·), ?_, ?_⟩
      · simpa [List.append_assoc] using range_split hidx_lt
      · intro i hi
        rw [List.mem_range] at hi
        have hni := hnone i (by omega)
        simp [hni]
    · rw [ite_eq_right (by simp [hhit])]
      apply ih (j + 1) (kmpStep needle pi x k) hxs (by omega) hstep'
      intro i hi hpref
      by_cases hlt : i + needle.length ≤ j
      · exact hnone i hlt hpref
      · have hieq : i = j + 1 - needle.length := by omega
        have hlen_le : needle.length ≤ j + 1 := by omega
        rw [hieq] at hpref
        have hsuf := (suffix_take_iff_prefix_drop hlen_le hj_lt).mpr hpref
        have hle := hstep'.2.2.2 needle.length (Nat.le_refl _) (Nat.le_refl _) (by simpa using hsuf)
        have hle2 := hstep'.2.1
        omega

/-- `find_subslice` finds the exact same first match index as `subseq`'s reference scan. -/
theorem findSubslice_eq (a b : List Nat) (ha : a ≠ []) :
    findSubslice a b = (List.range (b.length + 1 - a.length)).find? (fun i => a <+: b.drop i) := by
  unfold findSubslice
  have hne : a.isEmpty = false := by cases a with | nil => exact absurd rfl ha | cons _ _ => rfl
  rw [ite_eq_right (by simp [hne])]
  by_cases hgt : a.length > b.length
  · rw [ite_eq_left hgt]
    have h0 : b.length + 1 - a.length = 0 := by omega
    rw [h0]; rfl
  · rw [ite_eq_right hgt]
    obtain ⟨hpi, hpilen⟩ := kmpPrefix_valid a
    apply kmpSearchAux_spec a (kmpPrefix a) b 0 0 b ha hpi hpilen rfl (Nat.zero_le _)
    · refine ⟨Nat.zero_le _, Nat.zero_le _, by simp, ?_⟩
      intro k _ _ hk
      have hlen := hk.length_le
      simp only [List.take_zero, List.length_nil] at hlen
      cases k with
      | zero => omega
      | succ c =>
        have h1 : (a.take (c + 1)).length > 0 := by
          rw [List.length_take]; have := List.length_pos_iff.mpr ha; omega
        omega
    · intro i hi
      have hpos : 0 < a.length := List.length_pos_iff.mpr ha
      omega

/-- KMP overlap loop (`find_overlap`). -/
def kmpOverlapAux (pat pi : List Nat) (k : Nat) : List Nat → Nat
  | [] => k
  | x :: rest => kmpOverlapAux pat pi (kmpStep pat pi x k) rest

def findOverlap (a b : List Nat) : Option Nat :=
  if a.length ≤ 1 ∨ b.isEmpty then none
  else
    let m := min b.length (a.length - 1)
    let pat := b.take m
    let k := kmpOverlapAux pat (kmpPrefix pat) 0 (a.drop (a.length - m))
    if k > 0 then some (a.length - k) else none

theorem kmpOverlapAux_spec (pat pi text : List Nat) (j k : Nat) (rest : List Nat)
    (hpi : ValidPi pat pi) (hpilen : pi.length = pat.length)
    (hrest : rest = text.drop j) (hj : j ≤ text.length)
    (hk : MaxMatch pat (text.take j) pat.length k) :
    MaxMatch pat text pat.length (kmpOverlapAux pat pi k rest) := by
  induction rest generalizing j k with
  | nil =>
    have hge : text.length ≤ j := by
      have := congrArg List.length hrest
      simp at this; omega
    have hjeq : j = text.length := Nat.le_antisymm hj hge
    subst hjeq
    simpa [kmpOverlapAux] using hk
  | cons x xs ih =>
    have hj_lt : j < text.length := by
      cases h : decide (j < text.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have hge : text.length ≤ j := by simp at h; omega
        rw [List.drop_eq_nil_of_le hge] at hrest
        cases hrest
    have hx : text[j] = x := by
      have := List.drop_eq_getElem_cons hj_lt
      rw [← hrest] at this
      exact (List.cons.inj this).1.symm
    have hxs : xs = text.drop (j + 1) := by
      have := List.drop_eq_getElem_cons hj_lt
      rw [← hrest] at this
      exact (List.cons.inj this).2
    have htake : text.take (j + 1) = text.take j ++ [x] := by
      rw [List.take_succ_eq_append_getElem hj_lt, hx]
    have hstep := kmpStep_max x k hpi (by have := hk.2.1; omega) hk
    rw [← htake] at hstep
    have hstep' : MaxMatch pat (text.take (j + 1)) pat.length (kmpStep pat pi x k) :=
      ⟨hstep.2.1, hstep.2.1, hstep.2.2.1, fun b _ hbp hbs => hstep.2.2.2 b (by omega) hbp hbs⟩
    exact ih (j + 1) (kmpStep pat pi x k) hxs (by omega) hstep'

theorem range'_split {start len idx : Nat} (hlt : idx < len) :
    List.range' start len =
      List.range' start idx ++ (start + idx) :: List.range' (start + idx + 1) (len - idx - 1) := by
  have h1 : len = idx + (1 + (len - idx - 1)) := by omega
  conv => lhs; rw [h1, ← List.range'_append]
  rw [show start + 1 * idx = start + idx by omega]
  rw [← List.range'_append]
  simp [List.range'_succ]

/-- `find_overlap` finds the exact same least overlap index `i ∈ 1..a.length` as `superpose`. -/
theorem findOverlap_eq (a b : List Nat) :
    findOverlap a b = (List.range' 1 (a.length - 1)).find? (fun i => a.drop i <+: b) := by
  unfold findOverlap
  by_cases htriv : a.length ≤ 1 ∨ b.isEmpty
  · rw [ite_eq_left htriv]
    symm
    rw [List.find?_eq_none]
    intro i hi
    rw [List.mem_range'] at hi
    rcases htriv with ha | hb
    · omega
    · have hbnil : b = [] := List.isEmpty_iff.mp hb
      subst hbnil
      have hne : a.drop i ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      simp [hne]
  · rw [ite_eq_right htriv]
    have ha_gt : ¬ a.length ≤ 1 := fun h => htriv (.inl h)
    have hb_ne : ¬ b.isEmpty = true := fun h => htriv (.inr h)
    have hb_pos : 0 < b.length := by
      cases b with | nil => simp at hb_ne | cons _ _ => simp
    let m := min b.length (a.length - 1)
    let pat := b.take m
    let text := a.drop (a.length - m)
    have hm_le_b : m ≤ b.length := Nat.min_le_left ..
    have hm_lt_a : m < a.length := by have := Nat.min_le_right b.length (a.length - 1); omega
    have hpat_len : pat.length = m := List.length_take_of_le hm_le_b
    have htext_len : text.length = m := by simp [text]; omega
    obtain ⟨hpi, hpilen⟩ := kmpPrefix_valid pat
    have hmax := kmpOverlapAux_spec pat (kmpPrefix pat) text 0 0 text hpi hpilen rfl (Nat.zero_le _)
      ⟨Nat.zero_le _, Nat.zero_le _, by simp, fun l _ _ hl => by
        have hlen := hl.length_le
        simp only [List.take_zero, List.length_nil] at hlen
        cases l with
        | zero => omega
        | succ c =>
          have : (pat.take (c + 1)).length > 0 := by rw [List.length_take]; omega
          omega⟩
    -- Equivalence between `pat.take l <:+ text` and `a.drop (a.length - l) <+: b` for `l ≤ m`.
    have hequiv : ∀ l, l ≤ m → (pat.take l <:+ text ↔ a.drop (a.length - l) <+: b) := by
      intro l hl
      have hpt : pat.take l = b.take l := by
        simp only [pat, List.take_take, Nat.min_eq_left hl]
      have hadrop : text.drop (m - l) = a.drop (a.length - l) := by
        simp only [text, List.drop_drop]
        congr 1; omega
      rw [hpt]
      constructor
      · rintro ⟨u, hu⟩
        have hulen : u.length = m - l := by
          have := congrArg List.length hu
          rw [List.length_append, htext_len, List.length_take_of_le (by omega)] at this; omega
        have hbl : a.drop (a.length - l) = b.take l := by
          rw [← hadrop, ← hu, ← hulen, List.drop_left]
        rw [hbl]
        exact List.take_prefix l b
      · intro hpref
        have hlen_eq : (a.drop (a.length - l)).length = l := by simp; omega
        obtain ⟨v, hv⟩ := hpref
        have hbl : b.take l = a.drop (a.length - l) := by
          rw [← hv]
          simp [hlen_eq]
        rw [hbl, ← hadrop]
        exact ⟨text.take (m - l), List.take_append_drop (m - l) text⟩
    let k := kmpOverlapAux pat (kmpPrefix pat) 0 text
    change (if k > 0 then some (a.length - k) else none) = _
    have hk_le_m : k ≤ m := by have := hmax.2.1; omega
    by_cases hk_pos : k > 0
    · rw [ite_eq_left hk_pos]
      have hpref_k : a.drop (a.length - k) <+: b := (hequiv k hk_le_m).mp hmax.2.2.1
      symm
      rw [List.find?_eq_some_iff_append]
      have hidx_lt : a.length - k - 1 < a.length - 1 := by omega
      have h1 : 1 + (a.length - k - 1) = a.length - k := by omega
      refine ⟨by simpa using hpref_k, List.range' 1 (a.length - k - 1),
        List.range' (a.length - k + 1) (a.length - 1 - (a.length - k - 1) - 1), ?_, ?_⟩
      · have hs := range'_split (start := 1) hidx_lt
        rw [h1] at hs
        exact hs
      · intro i hi
        rw [List.mem_range'] at hi
        have hnot : ¬ a.drop i <+: b := by
          intro hpref_i
          have hlen_i : (a.drop i).length ≤ b.length := hpref_i.length_le
          simp only [List.length_drop] at hlen_i
          have hli_le_m : a.length - i ≤ m := by omega
          have hi_eq : a.length - (a.length - i) = i := by omega
          rw [← hi_eq] at hpref_i
          have hsuf := (hequiv (a.length - i) hli_le_m).mpr hpref_i
          have hle := hmax.2.2.2 (a.length - i) (by omega) (by omega) hsuf
          omega
        simp [hnot]
    · rw [ite_eq_right hk_pos]
      symm
      rw [List.find?_eq_none]
      intro i hi
      rw [List.mem_range'] at hi
      simp only [decide_eq_true_eq]
      intro hpref_i
      have hlen_i : (a.drop i).length ≤ b.length := hpref_i.length_le
      simp only [List.length_drop] at hlen_i
      have hli_le_m : a.length - i ≤ m := by omega
      have hi_eq : a.length - (a.length - i) = i := by omega
      rw [← hi_eq] at hpref_i
      have hsuf := (hequiv (a.length - i) hli_le_m).mpr hpref_i
      have hle := hmax.2.2.2 (a.length - i) (by omega) (by omega) hsuf
      omega

end AcSequences

#print axioms AcSequences.length_right
#print axioms AcSequences.isVar_right
#print axioms AcSequences.concat_right
#print axioms AcSequences.insert_right
#print axioms AcSequences.sort_right
#print axioms AcSequences.erase0_right
#print axioms AcSequences.eraseDup_right
#print axioms AcSequences.unionFuel_right
#print axioms AcSequences.union_right
#print axioms AcSequences.contains_right
#print axioms AcSequences.isSorted_right
#print axioms AcSequences.noAdjacentDuplicates_right
#print axioms AcSequences.compare_right
#print axioms AcSequences.sharesVar_right
#print axioms AcSequences.subseq_right
#print axioms AcSequences.subset_right
#print axioms AcSequences.superposeAC_right
#print axioms AcSequences.superpose_right
#print axioms AcSequences.compare_total
#print axioms AcSequences.compare_concat
#print axioms AcSequences.kmpPrefix_valid
#print axioms AcSequences.findSubslice_eq
#print axioms AcSequences.findOverlap_eq
#print axioms AcSequences.findSubslice_one
#print axioms AcSequences.MaxMatch.in_range

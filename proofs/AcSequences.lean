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
| `subseq` | `engines/slean-base/src/ac.rs` `Seq::subseq` | `679c3fa4` |
| `subset` | `engines/slean-base/src/ac.rs` `Seq::subset` | `98ff2f1f` |
| `superposeAc`, `three` | `engines/slean-base/src/ac.rs` `Seq::superpose_ac` | `ba3c24ac` |
| `superpose` | `engines/slean-base/src/ac.rs` `Seq::superpose` | `47c54f4f` |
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

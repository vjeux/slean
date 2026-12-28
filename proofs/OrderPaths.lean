module
import all Lean.Meta.Tactic.Grind.Order.Util
import all Lean.Data.AssocList

/-!
# `grind`'s order solver: a number for a weight, and a list with its newest entry behind (spec 027 FR81, spec 006 FR19)

`grind`'s solver for orders knows the shortest path between any two of its terms: a weight, `u ≤ v + k` or `u < v + k`, in a list for each
term. slean has a weight in one word and the lists turned round (`ports/slean-meta-arena/src/grind/order.rs`). Here is proved, for all
weights and all lists, that each operation on these gives what Lean's own function gives, which is unfolded here.

* **A weight** `{ k, strict }` is the number `2 * k`, one less where it's strict (`word`). No two weights have one number (`word_inj`), and
  the order of the numbers is the order of the weights (`compare_right`). A sum of two strict weights is strict once, so one is added to
  the sum of their numbers (`plus_right`). Where such a number doesn't fit a word the code has the pair itself, for which it's Lean's
  function; which of the two forms a weight has goes by the weight alone, so equal weights are equal forms.
* **A list** (`Lean.AssocList`, whose newest entry stands in front) is a block whose newest entry is the last (`turned`). A key that comes
  twice, which only a program can make, is found and changed where Lean finds it first (`find_right`, `insert_right`).
* `place_right`: looking at so many keys at once, from the end, finds that place, however many they are.

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `word` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::new` | `ec298da2` |
| `k_right` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::k` | `bf4d2d22` |
| `strict_right` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::strict` | `66395f91` |
| `compare_right` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::compare` | `2c2d5c7d` |
| `plus_right` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::plus` | `c35b6fae` |
| `isNeg_right` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::is_neg` | `14124a2a` |
| `isZero_right` | `ports/slean-meta-arena/src/grind/order.rs` `Weight::is_zero` | `a509aa0e` |
| `place`, `place_right` | `ports/slean-meta-arena/src/grind/order.rs` `Ends::place` | `09593a3e` |
| `find_right` | `ports/slean-meta-arena/src/grind/order.rs` `Ends::find` | `52f5603f` |
| `insert_right` | `ports/slean-meta-arena/src/grind/order.rs` `Ends::insert` | `0d1403f4` |
-/

open Lean Lean.Meta.Grind.Order

namespace OrderPaths

/-! ## Weights -/

/-- A weight's number. -/
def word (w : Weight) : Int := 2 * w.k - if w.strict then 1 else 0

/-- `Weight::k`: the number halved, rounded down, and one more where it's odd. -/
theorem k_right (w : Weight) : word w / 2 + word w % 2 = w.k := by
  unfold word; split <;> omega

/-- `Weight::strict`: an odd number. -/
theorem strict_right (w : Weight) : (word w % 2 == 1) = w.strict := by
  unfold word; cases w.strict <;> simp <;> omega

theorem word_inj {a b : Weight} (h : word a = word b) : a = b := by
  have hk := k_right a; have hs := strict_right a
  rw [h, k_right] at hk; rw [h, strict_right] at hs
  cases a; cases b; simp_all

theorem compare_right (a b : Weight) : a.compare b = compare (word a) (word b) := by
  unfold Weight.compare word
  simp only [compare, compareOfLessAndEq]
  cases a.strict <;> cases b.strict <;> simp <;> (repeat' split) <;> first | rfl | (exfalso; omega)

theorem plus_right (a b : Weight) :
    word (a.add b) = word a + word b + if a.strict && b.strict then 1 else 0 := by
  unfold Weight.add word
  cases a.strict <;> cases b.strict <;> simp <;> omega

theorem isNeg_right (w : Weight) : w.isNeg = decide (word w < 0) := by
  unfold Weight.isNeg word
  rw [Bool.eq_iff_iff]
  cases w.strict <;> simp <;> omega

theorem isZero_right (w : Weight) : w.isZero = (word w == 0) := by
  unfold Weight.isZero word
  rw [Bool.eq_iff_iff]
  cases w.strict <;> simp <;> omega

/-! ## Lists -/

variable {α : Type}

/-- The block of a list: its entries, the one in front the last. -/
def turned : AssocList Nat α → List (Nat × α)
  | .nil => []
  | .cons k v l => turned l ++ [(k, v)]

/-- The last place of `v` among `nodes`. -/
def last (nodes : List Nat) (v : Nat) : Option Nat :=
  match nodes with
  | [] => none
  | n :: rest => match last rest v with
    | some i => some (i + 1)
    | none => if n == v then some 0 else none

/-- `Ends::place`: `n` of them at a time, from the end; the first part that has `v` says where. -/
def place (n : Nat) (hn : 0 < n) (nodes : List Nat) (v : Nat) : Option Nat :=
  if _h : nodes = [] then none else
  let before := nodes.length - n
  match last (nodes.drop before) v with
  | some i => some (before + i)
  | none => place n hn (nodes.take before) v
termination_by nodes.length
decreasing_by
  have := List.length_pos_iff.2 ‹_›
  simp only [List.length_take]; omega

theorem last_append (a b : List Nat) (v : Nat) :
    last (a ++ b) v = match last b v with | some i => some (a.length + i) | none => last a v := by
  induction a with
  | nil => simp [last]; split <;> simp_all
  | cons x a ih =>
    simp only [List.cons_append, last, ih, List.length_cons]
    cases last b v <;> simp <;> omega

theorem place_right (n : Nat) (hn : 0 < n) (nodes : List Nat) (v : Nat) : place n hn nodes v = last nodes v := by
  fun_induction place n hn nodes v with
  | case1 => rfl
  | case2 nodes h before i hi =>
    conv => rhs; rw [← List.take_append_drop (nodes.length - n) nodes, last_append, hi]
    simp only [List.length_take]; congr 1; omega
  | case3 nodes h before hi ih =>
    rw [ih]
    conv => rhs; rw [← List.take_append_drop (nodes.length - n) nodes, last_append, hi]

theorem last_snoc (a : List Nat) (x v : Nat) :
    last (a ++ [x]) v = if x == v then some a.length else last a v := by
  rw [last_append]; simp only [last]; split <;> simp_all

theorem last_lt {nodes : List Nat} {v i : Nat} (h : last nodes v = some i) : i < nodes.length := by
  induction nodes generalizing i with
  | nil => simp [last] at h
  | cons x a ih =>
    simp only [last] at h
    cases hl : last a v with
    | some j => rw [hl] at h; have := ih hl; simp at h ⊢; omega
    | none => rw [hl] at h; simp at h ⊢; omega

/-- The place of `v` in the block of `l`. -/
def at_ (l : AssocList Nat α) (v : Nat) : Option Nat := last ((turned l).map (·.1)) v

/-- `Ends::find` -/
theorem find_right (l : AssocList Nat α) (v : Nat) :
    l.find? v = (at_ l v).bind fun i => (turned l)[i]?.map (·.2) := by
  induction l with
  | nil => rfl
  | cons k x l ih =>
    simp only [AssocList.find?, at_, turned, List.map_append, List.map_cons, List.map_nil, last_snoc, List.length_map]
    cases h : k == v with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih, at_]
      cases hl : last ((turned l).map (·.1)) v with
      | none => rfl
      | some i =>
        have hi := last_lt hl
        simp only [List.length_map] at hi
        simp [List.getElem?_append_left hi]

theorem contains_right (l : AssocList Nat α) (v : Nat) : l.contains v = (at_ l v).isSome := by
  induction l with
  | nil => rfl
  | cons k x l ih =>
    simp only [AssocList.contains, at_, turned, List.map_append, List.map_cons, List.map_nil, last_snoc]
    cases h : k == v <;> simp [ih, at_]

theorem replace_right (l : AssocList Nat α) (v : Nat) (x : α) (i : Nat) (h : at_ l v = some i) :
    turned (l.replace v x) = (turned l).set i (v, x) := by
  induction l with
  | nil => simp [at_, turned, last] at h
  | cons k y l ih =>
    simp only [at_, turned, List.map_append, List.map_cons, List.map_nil, last_snoc, List.length_map] at h
    simp only [AssocList.replace]
    cases hk : k == v with
    | true =>
      rw [hk] at h; simp at h; subst h
      simp [turned]
    | false =>
      rw [hk] at h; simp only [Bool.false_eq_true, ite_false] at h
      have hi := last_lt h
      simp only [List.length_map] at hi
      simp [turned, ih h, hi]

/-- `Ends::insert`: the entry of `v` where it stands, or a new one behind. (The key there is `v` already, so the code changes the value alone.) -/
theorem insert_right (l : AssocList Nat α) (v : Nat) (x : α) :
    turned (l.insert v x) = match at_ l v with
      | some i => (turned l).set i (v, x)
      | none => turned l ++ [(v, x)] := by
  unfold AssocList.insert
  rw [contains_right]
  cases h : at_ l v with
  | none => simp [turned]
  | some i => simp [replace_right l v x i h]

/-- What stands at the place that's found has the key that was looked for. -/
theorem key_at (l : AssocList Nat α) (v i : Nat) (h : at_ l v = some i) : (turned l)[i]?.map (·.1) = some v := by
  have key (nodes : List Nat) (i : Nat) (h : last nodes v = some i) : nodes[i]? = some v := by
    induction nodes generalizing i with
    | nil => simp [last] at h
    | cons x a ih =>
      simp only [last] at h
      cases hl : last a v with
      | some j => rw [hl] at h; simp at h; subst h; simpa using ih j hl
      | none => rw [hl] at h; simp at h; obtain ⟨hx, rfl⟩ := h; simp [hx]
  simpa using key _ i h

end OrderPaths

#print axioms OrderPaths.k_right
#print axioms OrderPaths.strict_right
#print axioms OrderPaths.word_inj
#print axioms OrderPaths.compare_right
#print axioms OrderPaths.plus_right
#print axioms OrderPaths.isNeg_right
#print axioms OrderPaths.isZero_right
#print axioms OrderPaths.place_right
#print axioms OrderPaths.find_right
#print axioms OrderPaths.insert_right
#print axioms OrderPaths.key_at

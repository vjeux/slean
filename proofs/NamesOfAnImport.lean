/-!
# The constant that a name is among an import's (spec 036 FR4, lean4's `src/Lean/ConstTrie.lean` and `src/library/const_cache.cpp`)

Since 4.37 an import's constants are in a tree by the parts of their names, one for each module, and where several modules have something below a name, a node over theirs. A node's children are sorted by the hashes of their names, and the
one that's wanted is the first whose hash isn't less than the name's (`findChildIdx?`). Lean looks for it by halves. slean looks where the hash says that it about is, and every second step at the half, as somebody can choose hashes for which
the first guess is always wrong.

**What is to be shown:** whatever place a step looks at, as long as it's one of those that are left, the search ends where the search by halves does (`the_same_place`): the place doesn't depend on the steps, as there is only one first
place with a hash that isn't less than `h` (`only_one`). How many steps it takes is no question of right or wrong: every second one halves what's left.

Each node over several modules' is made when somebody first goes through it, of the children of theirs, sorted by hash and module. **What is to be shown:** where no two of these have both in common, any sort gives the same list
(`sorted_either_way`), so a quicker one than Lean's does. Where two have, Lean's own steps sort them.

An answer is asked for again and again, and Lean keeps those that it gave in a table of the import (`const_cache.cpp`). slean keeps the node of each name that was asked for, and of its prefixes. **What is to be shown:** from a prefix's node the
rest of the name leads where all of it leads from the root (`from_a_prefix`), and who takes an entry out of the table gets what the search in that import's tree gives (`from_the_table`), whoever put it there, in whichever order, and with
whatever other imports in the same table: an entry has the tree that it's of, and a tree doesn't change. The control has a table that goes by the name alone: there an import gets another one's answer (`by_the_name_alone`).

The names that one module's extra ones take from another's (spec 015 FR73) are looked for over all of an import's trees at once. **What is to be shown:** the constants whose names' hashes no extra one has can be left out
(`comes_to_each`).

| here | in the code | as read |
|---|---|---|
| `search`, `picks` any function of the step and what's left | `engines/slean-rt/src/containers/const_trie.rs` `first_at_least` | `f3ba82ac` |
| `IsFirst`, of the children's hashes | `engines/slean-rt/src/containers/const_trie.rs` `find_child_idx` | `31be2d75` |
| `quick`: sorted by numbers that have hash, module and place, and no two neighbours with one hash and one module; else `leans` | `ports/slean-lean/src/env/const_trie.rs` `sort_children` | `2f940781` |
| `below`, one step of Lean's two walks (`findEntryAux`, `findAux`) | `engines/slean-rt/src/containers/const_trie.rs` `Node::below` | `44fd36c4` |
| | `engines/slean-rt/src/containers/const_trie.rs` `tree_find` | `121416e0` |
| | `engines/slean-rt/src/containers/const_trie.rs` `trie_find_aux` | `131709f1` |
| `take`: what's there, or what the search gives from the longest prefix that is, which is put there then | `engines/slean-rt/src/containers/const_trie.rs` `LookupCache::take` | `ed2c04ae` |
| the same: `find?`, by the tree and the name | `engines/slean-rt/src/containers/const_trie.rs` `CacheEntry::of` | `70d8f1e0` |
| `others`: an entry that somebody else has put there stays | `engines/slean-rt/src/containers/const_trie.rs` `LookupCache::put` | `397d3f74` |
| what's asked of an entry: the constant with its module, the module alone, the constant alone (of an import whose files are asked these say it: NamesInFiles.lean) | `engines/slean-rt/src/containers/const_trie.rs` `LookupCache::find_entry` | `bd5dc356` |
| | `engines/slean-rt/src/containers/const_trie.rs` `LookupCache::find_mod_idx` | `91464242` |
| | `engines/slean-rt/src/containers/const_trie.rs` `find_cached` | `273e6f8c` |
| `Comes`: below the root and each node that an extra name has, those of the hashes that the extra ones have there | `ports/slean-lean/src/env/const_trie.rs` `taken_names` | `c213fcb2` |
-/

namespace NamesOfAnImport

/-! ## The search among a node's children -/

/-- The hashes of the `n` children are sorted. -/
def Sorted (n : Nat) (hash : Nat → Nat) : Prop := ∀ i j, i ≤ j → j < n → hash i ≤ hash j

/-- `i` is the first place with a hash that isn't less than `h`, or `n` where there's none. -/
def IsFirst (n : Nat) (hash : Nat → Nat) (h i : Nat) : Prop :=
  i ≤ n ∧ (∀ j, j < i → hash j < h) ∧ (∀ j, i ≤ j → j < n → h ≤ hash j)

/-- There is only one such place. -/
theorem only_one {n h i k : Nat} {hash : Nat → Nat} (a : IsFirst n hash h i) (b : IsFirst n hash h k) : i = k := by
  obtain ⟨an, al, ag⟩ := a
  obtain ⟨bn, bl, bg⟩ := b
  rcases Nat.lt_trichotomy i k with lt | rfl | gt
  · have := bl i lt; have := ag i (Nat.le_refl i) (Nat.lt_of_lt_of_le lt bn); omega
  · rfl
  · have := al k gt; have := bg k (Nat.le_refl k) (Nat.lt_of_lt_of_le gt an); omega

/-- The loop, where step `step` picks the place `picks step lo hi` of the `hi - lo` that are left, or the last one where that's past them. (What the code knows besides, the hashes before `lo` and at `hi` and whether the next step
halves, is known from `step`, `lo` and `hi`.) -/
def search (hash : Nat → Nat) (h : Nat) (picks : Nat → Nat → Nat → Nat) (step lo hi : Nat) : Nat :=
  if _ : lo < hi then
    let place := lo + min (picks step lo hi) (hi - lo - 1)
    if hash place < h then search hash h picks (step + 1) (place + 1) hi else search hash h picks (step + 1) lo place
  else lo
termination_by hi - lo

/-- Lean's own: by halves. -/
def byHalves (_ lo hi : Nat) : Nat := (hi - lo) / 2

/-- The loop ends at the first place, as long as what it has left out isn't that. -/
theorem search_is_first {n h : Nat} {hash : Nat → Nat} (sorted : Sorted n hash) (picks : Nat → Nat → Nat → Nat) (step lo hi : Nat)
    (ordered : lo ≤ hi) (within : hi ≤ n) (before : ∀ j, j < lo → hash j < h) (after : ∀ j, hi ≤ j → j < n → h ≤ hash j) :
    IsFirst n hash h (search hash h picks step lo hi) := by
  unfold search
  by_cases left : lo < hi
  · simp only [left, dite_true]
    have low : lo ≤ lo + min (picks step lo hi) (hi - lo - 1) := by omega
    have high : lo + min (picks step lo hi) (hi - lo - 1) < hi := by omega
    generalize lo + min (picks step lo hi) (hi - lo - 1) = place at low high
    split
    · rename_i less
      refine search_is_first sorted picks (step + 1) (place + 1) hi (by omega) within ?_ after
      intro j lt
      exact Nat.lt_of_le_of_lt (sorted j place (by omega) (by omega)) less
    · rename_i less
      refine search_is_first sorted picks (step + 1) lo place low (by omega) before ?_
      intro j ge lt
      exact Nat.le_trans (Nat.le_of_not_lt less) (sorted place j ge lt)
  · simp only [left, dite_false]
    have same : lo = hi := by omega
    subst same
    exact ⟨within, before, after⟩
termination_by hi - lo

/-- **Whatever its steps look at, the search ends where the one by halves does.** -/
theorem the_same_place {n h : Nat} {hash : Nat → Nat} (sorted : Sorted n hash) (picks : Nat → Nat → Nat → Nat) :
    search hash h picks 0 0 n = search hash h byHalves 0 0 n := by
  have whole : ∀ picks, IsFirst n hash h (search hash h picks 0 0 n) := fun picks =>
    search_is_first sorted picks 0 0 n (Nat.zero_le n) (Nat.le_refl n) (fun _ lt => absurd lt (Nat.not_lt_zero _)) (fun _ ge lt => absurd lt (Nat.not_lt.mpr ge))
  exact only_one (whole picks) (whole byHalves)

/-! ## The order of a node's children -/

/-- Any two lists of the same elements, both in the order that `first` says, are one, if `first` says of no two elements that each comes before the other. -/
theorem one_order {α : Type} {first : α → α → Prop} (asym : ∀ a b, first a b → ¬ first b a) :
    ∀ {xs ys : List α}, xs.Perm ys → xs.Pairwise first → ys.Pairwise first → xs = ys
  | [], ys, same, _, _ => by simpa using same.symm.eq_nil
  | x :: xs, [], same, _, _ => by simpa using same.eq_nil
  | x :: xs, y :: ys, same, xo, yo => by
    have head : x = y := by
      have hx : x ∈ y :: ys := same.subset (List.mem_cons_self ..)
      have hy : y ∈ x :: xs := same.symm.subset (List.mem_cons_self ..)
      rcases List.mem_cons.mp hx with e | inYs
      · exact e
      rcases List.mem_cons.mp hy with e | inXs
      · exact e.symm
      have yx := (List.pairwise_cons.mp yo).1 x inYs
      have xy := (List.pairwise_cons.mp xo).1 y inXs
      exact absurd yx (asym x y xy)
    subst head
    rw [one_order asym (List.Perm.cons_inv same) (List.pairwise_cons.mp xo).2 (List.pairwise_cons.mp yo).2]

/-- A child: its key's hash, its module's index, and its place before the sort. -/
structure Child where
  hash : Nat
  module : Nat
  place : Nat

/-- What `foldChildGroups` sorts by. -/
def Child.first (a b : Child) : Prop := a.hash < b.hash ∨ (a.hash = b.hash ∧ a.module < b.module)

/-- **Where Lean's sort leaves every two neighbours told apart, as the quicker one has shown that it does, both give one list.** (`leans` and `quick` are what the two sorts give of `all`. Each puts the lesser first; that no two of one hash are
of one module is what the code looks at after the quicker sort.) -/
theorem sorted_either_way {all leans quick : List Child} (l : leans.Perm all) (q : quick.Perm all) (lo : leans.Pairwise Child.first) (qo : quick.Pairwise Child.first) : leans = quick :=
  one_order (fun a b ab ba => by unfold Child.first at ab ba; omega) (l.trans q.symm) lo qo

/-! ## A name's node, from its prefix's -/

variable {Node Part : Type}

/-- The node of a name: from the root one step for each of its parts. -/
def nodeOf (below : Node → Part → Option Node) (root : Node) (name : List Part) : Option Node :=
  name.foldl (fun at' part => at'.bind (below · part)) (some root)

/-- **From the node of a prefix the rest of the name's parts lead where all of them lead from the root**, also where the prefix has none: then the name has none. -/
theorem from_a_prefix (below : Node → Part → Option Node) (root : Node) (pre rest : List Part) :
    rest.foldl (fun at' part => at'.bind (below · part)) (nodeOf below root pre) = nodeOf below root (pre ++ rest) := by
  simp [nodeOf, List.foldl_append]

/-! ## The names that a module's extra ones take -/

section Taken

variable {Hash : Type} (hash : Part → Hash)

/-- The names that the walk comes to, a name's last part first: the root, and below a name that it came to each one whose last part has the hash of an extra name's there. (`extra n`: some module has an extra name that is `n` or begins
with it.) -/
inductive Comes (extra : List Part → Prop) : List Part → Prop
  | root : Comes extra []
  | step {name : List Part} {part its : Part} : Comes extra name → extra (its :: name) → hash its = hash part → Comes extra (part :: name)

/-- **The walk comes to every name that an extra one is or begins with.** What it leaves out takes no name and has none taken: for that one of the two has to be an extra one. -/
theorem comes_to_each (extra : List Part → Prop) (begins : ∀ part name, extra (part :: name) → extra name) : ∀ name, extra name → Comes hash extra name
  | [], _ => .root
  | part :: name, it => .step (comes_to_each extra begins name (begins part name it)) it rfl

end Taken

/-! ## The table of answers -/

variable {Tree Name Answer : Type} [DecidableEq Tree] [DecidableEq Name]

/-- What a table has: for a tree and a name, an answer. -/
abbrev Table (Tree Name Answer : Type) := List ((Tree × Name) × Answer)

/-- The answer that the table has for `n` in `t`. -/
def there (table : Table Tree Name Answer) (t : Tree) (n : Name) : Option Answer :=
  (table.find? fun e => e.1 = (t, n)).map (·.2)

/-- `take`: the answer, and the table then. `finds` is the search in a tree. Another thread can have put in what it likes to (`others`) between the look and the new entry, and if that has this one by now, there's no second. -/
def take (finds : Tree → Name → Answer) (table : Table Tree Name Answer) (others : Table Tree Name Answer) (t : Tree) (n : Name) : Answer × Table Tree Name Answer :=
  match there table t n with
  | some a => (a, others ++ table)
  | none => (finds t n, if (there (others ++ table) t n).isSome then others ++ table else ((t, n), finds t n) :: (others ++ table))

/-- Every entry has what the search gives for its tree and its name. -/
def Right (finds : Tree → Name → Answer) (table : Table Tree Name Answer) : Prop := ∀ e ∈ table, e.2 = finds e.1.1 e.1.2

/-- **Who takes an answer gets the search's**, and the table that's left is as right as what others put there. -/
theorem from_the_table (finds : Tree → Name → Answer) (table others : Table Tree Name Answer) (right : Right finds table) (theirs : Right finds others) (t : Tree) (n : Name) :
    (take finds table others t n).1 = finds t n ∧ Right finds (take finds table others t n).2 := by
  have all : Right finds (others ++ table) := by
    intro e mem
    rcases List.mem_append.mp mem with h | h
    · exact theirs e h
    · exact right e h
  unfold take
  cases h : there table t n with
  | some a =>
    refine ⟨?_, all⟩
    unfold there at h
    cases f : table.find? fun e => e.1 = (t, n) with
    | none => simp [f] at h
    | some e =>
      simp only [f, Option.map_some, Option.some.injEq] at h
      have is : e.1 = (t, n) := by simpa using List.find?_some f
      have := right e (List.mem_of_find?_eq_some f)
      rw [is] at this
      exact h ▸ this
  | none =>
    refine ⟨rfl, ?_⟩
    dsimp only
    split
    · exact all
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | h
      · rfl
      · exact all e h

/-- The control: a table that goes by the name alone gives one import another one's answer. -/
theorem by_the_name_alone : ∃ (finds : Bool → Unit → Nat) (table : List (Unit × Nat)),
    (∃ t, ∀ e ∈ table, e.2 = finds t e.1) ∧ ∃ t a, (table.find? fun e => e.1 = ()).map (·.2) = some a ∧ a ≠ finds t () :=
  ⟨fun t _ => if t then 1 else 2, [((), 1)], ⟨true, by simp⟩, false, 1, by simp, by decide⟩

end NamesOfAnImport

#print axioms NamesOfAnImport.only_one
#print axioms NamesOfAnImport.search_is_first
#print axioms NamesOfAnImport.the_same_place
#print axioms NamesOfAnImport.one_order
#print axioms NamesOfAnImport.sorted_either_way
#print axioms NamesOfAnImport.from_a_prefix
#print axioms NamesOfAnImport.comes_to_each
#print axioms NamesOfAnImport.from_the_table
#print axioms NamesOfAnImport.by_the_name_alone

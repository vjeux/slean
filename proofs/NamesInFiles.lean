/-!
# An import's constants, found in its modules' files instead of in their merged trees (`ports/slean-lean/src/env/pack_read/by_name.rs`, spec 012 FR45)

Since 4.37 each module has a tree of its constants by the parts of their names, and Lean's `finalizeImport` makes one of all modules' trees, level by level, while somebody searches it (`mergeModuleTreesLazy`, `src/Lean/ConstTrie.lean`). The
merging begins anew with each import. slean asks the modules' files, which have indexes by the hashes of whole names: each name that two of an import's modules have is settled as the import is made, by the
rule that Lean's tree goes by, and any other name is whatever the first file says that has it.

**What is to be shown:** for every name that's what Lean's search in the merged tree finds, the constant with its module's number: `the_same_entry`. It follows from three things:

* `in_the_merged_tree`: what Lean's search finds in a merged tree is what the modules' own trees have under the name, in the modules' order, put together by `resolve`. That's so for any names and any trees as `ModuleData.setupTries` makes
  them, whatever hashes the names have, and however the children of a node are put into groups, as long as each group has just those of one last part (`Group`). So it holds of each level as Lean makes it.
* `in_the_files`: a name that's settled is what `resolve` gives of all that have it; and of any other the first that's found is the only one.
* `settled_as_resolved`: `ByName::resolved` goes through them as `resolveImportedEntry` does. Where it meets two of which neither says all that the other does, the import goes Lean's own way, which reports them: `checkImportConflicts`
  finds the same two (`refused_as_lean_does`).

And `the_same_taken`: the names that one module's others take (spec 015 FR73) are those that `getModuleIdxFor?` leads elsewhere.

The controls: an import that takes the first one that it finds of a name that two modules have (`the_first_found_is_another`), and one whose trees have a name at the root, which no index can say, so such an import goes Lean's way
(`ByName::of`, `Not::There`).

| here | in the code | as read |
|---|---|---|
| `Import.entry` | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::entry` | `bbf761ca` |
| `Import.several`, and that each name that two have is there | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::settle` | `cb2387d9` |
| `resolved` | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::resolved` | `83bc398d` |
| `taken` | `ports/slean-lean/src/env/pack_read/by_name.rs` `taken_of` | `f9a66089` |
| which module has which names: what's asked of each file | `ports/slean-lean/src/env/import_walk.rs` `Whole::by_name` | `58ddd784` |
| the same: the levels of the parts that the two scopes have of a module | `ports/slean-lean/src/env/module_data.rs` `levels_of` | `3c748f51` |
| the same: the part that says a module's `extraConstNames` | `ports/slean-lean/src/env/module_data.rs` `ir_part` | `131b5ebe` |
| the same: a file's index says just these of a module | `engines/slean-pack/src/form/agree.rs` `go_by_functions` | `52a35c6b` |
| the trees, for whoever goes through them: of the same modules, merged as Lean does | `ports/slean-lean/src/env/module_data.rs` `merged_later` | `70d11817` |
| | `ports/slean-lean/src/env/module_data.rs` `merged` | `90d927e9` |
| | `ports/slean-lean/src/env/module_data.rs` `maps_by_name` | `88660e53` |
| who looks for a name in such a tree asks the files | `engines/slean-rt/src/containers/const_trie.rs` `OfFiles::of` | `30c92a37` |
| | `engines/slean-rt/src/containers/const_trie.rs` `entry_in` | `f48591a0` |

What's taken for granted: that each file's index finds just the names that its modules have, wherever these are (proofs/NamesOfOwnFiles.lean: `asks_all`, `two_are_told`), and that what somebody has found is told again as it was
(proofs/FoundByOneLook.lean). The files are those that the import has read, and stay as they are.
-/

namespace NamesInFiles

/-! ## Names and trees -/

/-- A part of a name. -/
abbrev Name (P : Type) := List P

variable {P V : Type} [DecidableEq P]

/-- A module's own tree: below a node's name, its value, if it has one, and the nodes of the names that are one part longer. (`leaf`, `inner` and `node` are one here: the absence of children is the empty list.) -/
inductive Trie (P V : Type) where
  | node (val : Option V) (children : List (P × Trie P V))

namespace Trie

def val : Trie P V → Option V
  | node v _ => v

def children : Trie P V → List (P × Trie P V)
  | node _ cs => cs

/-- The child of a last part (`findChildIdx?`: the first one of the run with its hash whose last part is this. NamesOfAnImport.lean has why the place doesn't depend on how it's looked for). -/
def child (t : Trie P V) (p : P) : Option (Trie P V) := (t.children.find? (·.1 = p)).map (·.2)

/-- `ConstTrie.find?`: from the root one step for each part, the first one first. -/
def find : Trie P V → Name P → Option V
  | t, [] => t.val
  | t, p :: n => match t.child p with
    | some c => c.find n
    | none => none
termination_by _ n => n.length

/-- No two children of a node have one last part. So `ofArrays` and `ofNames` make them: an edge goes in once (`seen`). -/
inductive Apart : Trie P V → Prop
  | node {v cs} : (cs.map (·.1)).Nodup → (∀ c ∈ cs, Apart c.2) → Apart (node v cs)

end Trie

/-! ## The merged tree -/

/-- The nodes that several modules have for one name, each with its module's number, in the modules' order. -/
abbrev Cands (P V : Type) := List (Nat × Trie P V)

/-- What these have under the name that they're for. -/
def Cands.entries (cs : Cands P V) : List (V × Nat) := cs.filterMap fun c => c.2.val.map (·, c.1)

/-- Their children of one last part. -/
def Cands.below (cs : Cands P V) (p : P) : Cands P V := cs.filterMap fun c => (c.2.child p).map (c.1, ·)

/-- What `resolve` is asked: of one alone that's it, of none nothing. -/
def pick (resolve : List (V × Nat) → Option (V × Nat)) (es : List (V × Nat)) : Option (V × Nat) := if es.length < 2 then es.head? else resolve es

/-- What `findEntry?` finds of the name `n` in the tree that `mergeLazy` makes of `cs`, if somebody goes there: at a node of one module that one's own tree goes on (`.mod`), and at one of several the children are put into groups by
their last parts, and the one of the name's next part is merged in turn. No group of `n`'s next part: nothing. -/
def findMerged (resolve : List (V × Nat) → Option (V × Nat)) : Cands P V → Name P → Option (V × Nat)
  | [(i, t)], n => (t.find n).map (·, i)
  | cs, [] => pick resolve cs.entries
  | cs, p :: n => if cs.below p = [] then none else findMerged resolve (cs.below p) n
termination_by _ n => n.length

/-- What the modules' own trees have under `n`, each with its module's number, in the modules' order. -/
def has (cs : Cands P V) (n : Name P) : List (V × Nat) := cs.filterMap fun c => (c.2.find n).map (·, c.1)

theorem has_nil (cs : Cands P V) : has cs [] = cs.entries := by
  unfold has Cands.entries
  congr 1; funext c; rw [Trie.find]

theorem has_cons (cs : Cands P V) (p : P) (n : Name P) : has cs (p :: n) = has (cs.below p) n := by
  unfold has Cands.below
  rw [List.filterMap_filterMap]
  congr 1; funext c
  rw [Trie.find]
  cases h : c.2.child p <;> simp

theorem pick_one (resolve : List (V × Nat) → Option (V × Nat)) (x : Option (V × Nat)) : pick resolve x.toList = x := by
  cases x <;> simp [pick]

/-- **What Lean's search finds in a merged tree is what the modules' own trees have, put together by `resolve`.** -/
theorem in_the_merged_tree (resolve : List (V × Nat) → Option (V × Nat)) : ∀ (n : Name P) (cs : Cands P V), findMerged resolve cs n = pick resolve (has cs n)
  | n, [(i, t)] => by
    rw [findMerged]
    have : has [(i, t)] n = ((t.find n).map (·, i)).toList := by
      unfold has; cases h : t.find n <;> simp [h]
    rw [this, pick_one]
  | [], [] => by rw [findMerged, has_nil]; simp
  | [], c :: d :: cs => by rw [findMerged, has_nil]; simp
  | p :: n, [] => by rw [findMerged]; simp [Cands.below, has, pick]; simp
  | p :: n, c :: d :: cs => by
    rw [findMerged, has_cons]
    · split
      · next h => rw [h]; simp [has, pick]
      · exact in_the_merged_tree resolve n _
    · simp

/-! ## What the files say -/

/-- What an import has of a module: the names that it has, each with its value, where its tree is made of just these (`tree_of`). -/
structure Module (P V : Type) where
  names : List (Name P × V)

/-- The value of `n` in a module. -/
def Module.find (m : Module P V) (n : Name P) : Option V := (m.names.find? (·.1 = n)).map (·.2)

/-- An import: its modules in their order, and which names are settled. -/
structure Import (P V : Type) where
  modules : List (Module P V)
  several : List (Name P)

namespace Import

variable (i : Import P V)

/-- All that have `n`, each with its module's number, in the modules' order (`Together::with`: NamesOfOwnFiles.lean). -/
def all (n : Name P) : List (V × Nat) := i.modules.zipIdx.filterMap fun (m, k) => (m.find n).map (·, k)

/-- Each name that two modules have is settled (`two_are_told`, and `of_several`, which has all of them under each of the hashes that it's told). -/
def Settled : Prop := ∀ n, 2 ≤ (i.all n).length → n ∈ i.several

/-- `ByName::entry`: of a settled name what `resolve` gives of all that have it, and of any other whichever is found (`any`: of all that have it some one, in whatever order the files are asked, and nothing where none has it). -/
def entry (resolve : List (V × Nat) → Option (V × Nat)) (any : Name P → Option (V × Nat)) (n : Name P) : Option (V × Nat) :=
  if n ∈ i.several then pick resolve (i.all n) else any n

/-- Whoever asks the files for a name gets one of those that have it, if any has (`asks_all`). -/
def Any (any : Name P → Option (V × Nat)) : Prop := ∀ n, (any n = none → i.all n = []) ∧ ∀ e, any n = some e → e ∈ i.all n

/-- **A name that's settled is what `resolve` gives of all that have it, and of any other the first that's found is the only one.** -/
theorem in_the_files (resolve : List (V × Nat) → Option (V × Nat)) (any : Name P → Option (V × Nat)) (settled : i.Settled) (finds : i.Any any) (n : Name P) :
    i.entry resolve any n = pick resolve (i.all n) := by
  unfold entry
  split
  · rfl
  · next h =>
    have few : (i.all n).length < 2 := by
      have := settled n
      exact Nat.lt_of_not_le fun two => h (this two)
    obtain ⟨none', some'⟩ := finds n
    unfold pick; rw [ite_eq_left few]
    cases e : any n with
    | none => rw [none' e]; rfl
    | some x =>
      have mem := some' x e
      match all : i.all n with
      | [] => rw [all] at mem; cases mem
      | [y] => rw [all] at mem; simp at mem; rw [mem]; rfl
      | _ :: _ :: _ => rw [all] at few; simp at few; omega

end Import

/-! ## Both together -/

/-- The modules' own trees, each of the names that its file says it has (`ModuleData.setupTries`, whose `ofArrays` and `ofNames` are made of the names of the same arrays that the file's indexes are made of: `agrees`, in `slean_pack`'s `form::agree`). -/
def Same (i : Import P V) (trees : List (Trie P V)) : Prop :=
  trees.length = i.modules.length ∧ ∀ (k : Nat) (t : Trie P V) (m : Module P V), trees[k]? = some t → i.modules[k]? = some m → ∀ n, t.find n = m.find n

theorem has_of (i : Import P V) (trees : List (Trie P V)) (same : Same i trees) (n : Name P) : has (trees.zipIdx.map fun (t, k) => (k, t)) n = i.all n := by
  unfold has Import.all
  rw [List.filterMap_map]
  obtain ⟨len, same⟩ := same
  have : ∀ (from' : Nat) (ts : List (Trie P V)) (ms : List (Module P V)), ts.length = ms.length →
      (∀ (k : Nat) (t : Trie P V) (m : Module P V), ts[k]? = some t → ms[k]? = some m → ∀ n, t.find n = m.find n) →
      (ts.zipIdx from').filterMap ((fun c : Nat × Trie P V => (c.2.find n).map (·, c.1)) ∘ fun (t, k) => (k, t)) =
        (ms.zipIdx from').filterMap fun (m, k) => (m.find n).map (·, k) := by
    intro from' ts
    induction ts generalizing from' with
    | nil => intro ms len _; cases ms with
      | nil => rfl
      | cons _ _ => cases len
    | cons t ts ih =>
      intro ms len same
      cases ms with
      | nil => cases len
      | cons m ms =>
        have first := same 0 t m rfl rfl n
        have rest := ih (from' + 1) ms (by simpa using len) fun k t m ht hm => same (k + 1) t m (by simpa using ht) (by simpa using hm)
        simp only [List.zipIdx_cons, List.filterMap_cons, Function.comp, first]
        rw [← rest]
  exact this 0 trees i.modules len same

/-- **For every name the files say what Lean's search finds in the merged tree.** -/
theorem the_same_entry (resolve : List (V × Nat) → Option (V × Nat)) (any : Name P → Option (V × Nat)) (i : Import P V) (trees : List (Trie P V)) (same : Same i trees) (settled : i.Settled)
    (finds : i.Any any) (n : Name P) : i.entry resolve any n = findMerged resolve (trees.zipIdx.map fun (t, k) => (k, t)) n := by
  rw [in_the_merged_tree, has_of i trees same, Import.in_the_files i resolve any settled finds]

/-! ## What a name that several have is -/

section Settle

variable {C : Type} (subsumes : C → C → Bool)

/-- `resolveImportedEntry`: the first one, or a later one in its place that says all that it says and more; with the number of the first one's module. -/
def resolveImported : List (C × Nat) → Option (C × Nat)
  | [] => none
  | (c, i) :: rest => some (rest.foldl (fun w e => if subsumes e.1 w then e.1 else w) c, i)

/-- `ByName::resolved` of the private scope: the same, and nothing where two don't go together. -/
def resolved : List (C × Nat) → Option (Option (C × Nat))
  | [] => some none
  | (c, i) :: rest => (rest.foldlM (fun w e => if subsumes e.1 w then some e.1 else if subsumes w e.1 then some w else none) c).map fun w => some (w, i)

/-- `checkImportConflicts`, of one name that several have: whether it reports nothing. -/
def goTogether : List (C × Nat) → Bool
  | [] => true
  | (c, _) :: rest => (rest.foldl (fun (w, ok) e => if subsumes e.1 w then (e.1, ok) else (w, ok && subsumes w e.1)) (c, true)).2

theorem foldlM_some (rest : List (C × Nat)) (c w : C) (h : rest.foldlM (fun w e => if subsumes e.1 w then some e.1 else if subsumes w e.1 then some w else none) c = some w) :
    w = rest.foldl (fun w e => if subsumes e.1 w then e.1 else w) c := by
  induction rest generalizing c with
  | nil => simpa using h.symm
  | cons e rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons] at h ⊢
    split at h
    · next s => rw [ite_eq_left s]; exact ih _ (by simpa using h)
    · next s =>
      rw [ite_eq_right s]
      split at h
      · exact ih _ (by simpa using h)
      · simp at h

/-- **Where the import goes by names, what it settles is what `resolveImportedEntry` gives.** -/
theorem settled_as_resolved (its : List (C × Nat)) (r : Option (C × Nat)) (h : resolved subsumes its = some r) : r = resolveImported subsumes its := by
  cases its with
  | nil => simp only [resolved, Option.some.injEq] at h; rw [← h]; rfl
  | cons e rest =>
    obtain ⟨c, i⟩ := e
    simp only [resolved, Option.map_eq_some_iff] at h
    obtain ⟨w, h, rfl⟩ := h
    rw [foldlM_some subsumes rest c w h]; rfl

theorem not_ok (rest : List (C × Nat)) (c : C) : (rest.foldl (fun (w, ok) e => if subsumes e.1 w then (e.1, ok) else (w, ok && subsumes w e.1)) (c, false)).2 = false := by
  induction rest generalizing c with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons]
    split
    · exact ih _
    · simpa using ih c

/-- **It goes by names just where `checkImportConflicts` has nothing to say of any name.** (Lean leaves out the pairs that a direct import has compared, which that one's own import did by the same rule. So of a
name that it leaves out nothing is said twice, and here Lean's own way is gone, which leaves it out.) -/
theorem refused_as_lean_does (its : List (C × Nat)) : (resolved subsumes its).isSome = goTogether subsumes its := by
  cases its with
  | nil => rfl
  | cons e rest =>
    obtain ⟨c, i⟩ := e
    simp only [resolved, goTogether, Option.isSome_map]
    induction rest generalizing c with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.foldlM_cons, List.foldl_cons]
      split
      · simpa using ih e.1
      · split
        · next s => simpa [s] using ih c
        · next s =>
          simp only [Bool.not_eq_true] at s
          simp only [s, Bool.and_false, not_ok]; rfl

end Settle

/-! ## The names that are another module's -/

/-- What an import has under one name, in its order: of which module, and whether it's one of its code's names (`extraConstNames`) and no constant. -/
abbrev At := Nat × Bool

/-- The first module that has it as a constant, or as one of its code's. -/
def firstOf (its : List At) (isCode : Bool) : Option Nat := (its.find? (·.2 = isCode)).map (·.1)

/-- `getModuleIdxFor?`: of a name that looks like the compiler's (`made`) the first module whose code has it, else the first that has the constant; of any other the other way round. -/
def leadsTo (made : Bool) (its : List At) : Option Nat := (firstOf its made).or (firstOf its (!made))

/-- `taken_of` -/
def taken (made : Bool) (its : List At) : List (Nat × Nat) :=
  match (its.find? (·.2 = made)).or (its.find? (·.2 = !made)) with
  | none => []
  | some by' => (its.filter fun at' => at'.1 ≠ by'.1 && (at'.2 || by'.2)).map fun at' => (at'.1, by'.1)

/-- **A module is noted with the one that the name leads to**, and it's another one, which has something of its code's or takes the name by that. -/
theorem taken_leads (made : Bool) (its : List At) (m b : Nat) (h : (m, b) ∈ taken made its) : leadsTo made its = some b ∧ m ≠ b ∧ ∃ isCode, (m, isCode) ∈ its := by
  unfold taken at h
  unfold leadsTo firstOf
  cases first : its.find? (·.2 = made) with
  | some x =>
    simp only [first, Option.some_or, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨⟨a, c⟩, ⟨mem, ne, _⟩, rfl, rfl⟩ := h
    exact ⟨by simp, ne, c, mem⟩
  | none =>
    cases second : its.find? (·.2 = !made) with
    | none => simp [first, second] at h
    | some x =>
      simp only [first, second, Option.none_or, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at h
      obtain ⟨⟨a, c⟩, ⟨mem, ne, _⟩, rfl, rfl⟩ := h
      exact ⟨by simp, ne, c, mem⟩

/-- **And each module is noted whose code has a name that leads to another one.** -/
theorem the_same_taken (made : Bool) (its : List At) (m b : Nat) (mem : (m, true) ∈ its) (leads : leadsTo made its = some b) (ne : m ≠ b) : (m, b) ∈ taken made its := by
  unfold leadsTo firstOf at leads
  unfold taken
  cases first : its.find? (·.2 = made) with
  | some x =>
    simp only [first, Option.map_some, Option.some_or, Option.some.injEq] at leads
    simp only [Option.some_or, List.mem_map, List.mem_filter]
    exact ⟨(m, true), ⟨mem, by simp [leads, ne]⟩, by simp [leads]⟩
  | none =>
    cases second : its.find? (·.2 = !made) with
    | none => simp [first, second] at leads
    | some x =>
      simp only [first, second, Option.map_none, Option.none_or, Option.map_some, Option.some.injEq] at leads
      simp only [Option.none_or, List.mem_map, List.mem_filter]
      exact ⟨(m, true), ⟨mem, by simp [leads, ne]⟩, by simp [leads]⟩

/-! ## The controls -/

/-- An import that takes whatever it finds first of a name that two modules have can have another one than Lean. (Here the file that's asked first is the later module's.) -/
theorem the_first_found_is_another : ∃ (i : Import Nat Bool) (any : Name Nat → Option (Bool × Nat)), i.Any any ∧ i.several = [] ∧
    i.entry (·.head?) any [0] ≠ pick (·.head?) (i.all [0]) := by
  refine ⟨⟨[⟨[([0], true)]⟩, ⟨[([0], false)]⟩], []⟩, fun n => if n = [0] then some (false, 1) else none, ?_, rfl, by decide⟩
  intro n
  by_cases h : n = [0]
  · subst h; exact ⟨by simp, by decide⟩
  · refine ⟨fun _ => ?_, by simp [h]⟩
    have : ([0] : Name Nat) ≠ n := fun e => h e.symm
    simp [Import.all, Module.find, List.zipIdx, this]

/-- And one that only looks whether two constants say the same, one way round, would refuse a theorem beside the axiom that stands for it. -/
theorem one_way_is_not_enough : ∃ (subsumes : Bool → Bool → Bool) (its : List (Bool × Nat)), (resolved subsumes its).isSome = true ∧ subsumes false true = false ∧ its = [(true, 0), (false, 1)] :=
  ⟨fun a b => a || a == b, [(true, 0), (false, 1)], by decide, by decide, rfl⟩

end NamesInFiles

#print axioms NamesInFiles.in_the_merged_tree
#print axioms NamesInFiles.Import.in_the_files
#print axioms NamesInFiles.the_same_entry
#print axioms NamesInFiles.settled_as_resolved
#print axioms NamesInFiles.refused_as_lean_does
#print axioms NamesInFiles.taken_leads
#print axioms NamesInFiles.the_same_taken
#print axioms NamesInFiles.the_first_found_is_another
#print axioms NamesInFiles.one_way_is_not_enough

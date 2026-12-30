module

import all Init.Data.Array.QSort.Basic

/-!
# A module's prefix tree of names, made by whatever tells its names apart (spec 017 FR50, FR54)

Each part of a module's `.olean` has a prefix tree over the names of its constants since Lean 4.37 (`ModuleData.setupTries`): Lean makes it as it writes the file. A pack has
none, so who reads the module from there makes it, and who writes `.olean` files out of a pack does. Lean's `ConstTrie.ofArrays` goes by three tables of names: each one's value,
those whose edge from their prefix is known, and each one's children in the order in which these came. Ours (`tree_of`) gives each name a place in one list, by whatever tells
names apart: a pack's rows, each of which says its prefix's row, or the names' objects.

What has to hold: **the tree is Lean's, node by node, whatever the names' hashes are** (`by_rows`, `by_objects`), since `writeModule` puts it into an `.olean` file, and everybody
who goes through it sees its order. And no pack with two rows for one name gives another tree: it's refused, and each such pair is found (`no_twins`).

* **Lean's** is `ofArrays`, line by line as in its source, with `Builder.addName` and `Builder.toTrie`; `sorted` is `Array.qsort` by the hashes of the trees' names.
* **Ours** is `ours`: a name's prefixes come before it in the list (`come`), so that one pass from the end makes each node after all below it, and puts it before those of its
  prefix's children that came after it (`makes`). It sorts hashes, each with its node's place, by the same sort: that can't tell the one from the other (`qsort_map`).
* Two controls. Of two names with one hash the one that came later comes first, so it's the list's order that counts, not just which names there are
  (`Controls.the_order_counts`). And two rows for one name give two nodes where Lean has one (`Controls.two_rows_for_a_name`).

What's taken for granted: that `slean_base::sort::qsort` is Lean's `Array.qsort` (spec 002 FR39), that a pack's row for a name says the prefix's row and what comes after it, and
that the anonymous name is the first row alone (`TermTables::name` refuses others). A name's place is 0 while it isn't in the list: each tree begins without any.

| here | in the code | as read |
|---|---|---|
| `new`, `come`, `comes`, `makes`, `ours` | `engines/slean-base/src/const_trie.rs` `tree_of` | `dd20ac79` |
| `no_twins`: the pairs that it asks for | `engines/slean-pack/src/terms.rs` `TermTables::are_apart` | `f9bad4ff` |
| `by_rows`: a module read from a pack | `ports/slean-lean/src/env/pack_read.rs` `Builder::tree` | `b851764d` |
| `Names.up` of a row | `ports/slean-lean/src/env/pack_read.rs` `ByRows::above` | `8c526238` |
| `Rows.hashes`: its object's | `ports/slean-lean/src/env/pack_read.rs` `ByRows::hash` | `89b1f670` |
| `by_rows`: an `.olean` file made of a pack; which of the three shapes a node has | `engines/slean-pack/src/adapter.rs` `Back::tree` | `d288e7eb` |
| `Names.up` of a row | `engines/slean-pack/src/adapter.rs` `ByRows::above` | `c27d7d7c` |
| `Rows.hashes`: worked out from the prefix's and the last part | `engines/slean-pack/src/adapter.rs` `ByRows::hash` | `aebf014a` |
| the same: a row's prefix and last part | `engines/slean-pack/src/terms.rs` `TermTables::last_part` | `bd4306b4` |
| `Tree.mk`: gathered first, as the file has them in another order than they're made in | `engines/slean-pack/src/adapter.rs` `ByRows::make` | `64788d61` |
| `by_objects`: a module that's saved | `engines/slean-rt/src/containers/const_trie.rs` `of_objects` | `e7abd926` |
| `Names.up` of an object | `engines/slean-rt/src/containers/const_trie.rs` `ByObjects::above` | `9e4843c1` |
| its hash | `engines/slean-rt/src/containers/const_trie.rs` `ByObjects::hash` | `601907ae` |
| `Tree.mk` | `engines/slean-rt/src/containers/const_trie.rs` `trie_mk` | `83c8c8ff` |
| the same, of children in no array yet | `engines/slean-rt/src/containers/const_trie.rs` `trie_of` | `702e96f0` |
-/

namespace TreesByRows

/-- Names with their prefixes, and how many parts each has: `Lean.Name` with `parentOf` and `getNumParts`, or a pack's rows. -/
structure Names (N : Type) where
  root : N
  up : N → N
  parts : N → Nat
  parts_root : parts root = 0
  parts_up : ∀ n, n ≠ root → parts n = parts (up n) + 1

/-- `ConstTrie`, by `ConstTrie.mk`: which of the three shapes a node has follows from its value and its children. -/
inductive Tree (N α : Type) where
  | mk (key : N) (val : Option α) (below : List (Tree N α))

/-- `ConstTrie.key` -/
def Tree.key {N α : Type} : Tree N α → N
  | .mk key _ _ => key

variable {N K α : Type} [DecidableEq N] [DecidableEq K]

/-! ## The sort -/

section
variable {α β : Type}

theorem map_swap (f : α → β) {n : Nat} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) : (as.swap i j hi hj).map f = (as.map f).swap i j hi hj := by
  ext k hk
  simp only [Vector.getElem_map, Vector.getElem_swap]
  split <;> try split
  all_goals rfl

theorem loop_map (f : α → β) (lt : β → β → Bool) {n lo hi : Nat} (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (h₁ : lo ≤ i) (h₂ : i ≤ k) (h₃ : k ≤ hi) :
    Array.qpartition.loop lt lo hi hhi (f pivot) (as.map f) i k h₁ h₂ h₃ =
      let r := Array.qpartition.loop (fun a b => lt (f a) (f b)) lo hi hhi pivot as i k h₁ h₂ h₃
      (r.1, r.2.map f) := by
  induction hm : hi - k generalizing as i k with
  | zero =>
    have : ¬k < hi := by omega
    rw [Array.qpartition.loop, Array.qpartition.loop]
    simp only [this, dite_false, map_swap]
  | succ m ih =>
    have hk : k < hi := by omega
    rw [Array.qpartition.loop, Array.qpartition.loop]
    simp only [hk, dite_true, Vector.getElem_map]
    split
    · rw [← map_swap]; exact ih _ _ _ _ _ _ (by omega)
    · exact ih _ _ _ _ _ _ (by omega)

theorem qpartition_map (f : α → β) (lt : β → β → Bool) {n lo hi : Nat} (as : Vector α n) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Array.qpartition (as.map f) lt lo hi w hlo hhi =
      let r := Array.qpartition as (fun a b => lt (f a) (f b)) lo hi w hlo hhi
      (r.1, r.2.map f) := by
  have swap (as : Vector α n) (i j k l : Nat) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
      (if lt (as.map f)[i] (as.map f)[j] then (as.map f).swap k l hk hl else as.map f) = (if lt (f as[i]) (f as[j]) then as.swap k l hk hl else as).map f := by
    simp only [Vector.getElem_map]; split
    · rw [map_swap]
    · rfl
  unfold Array.qpartition
  simp only [swap]
  rw [Vector.getElem_map, loop_map]

theorem qsort_sort_map (f : α → β) (lt : β → β → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Array.qsort.sort lt (as.map f) lo hi w hlo hhi = (Array.qsort.sort (fun a b => lt (f a) (f b)) as lo hi w hlo hhi).map f := by
  induction hm : hi - lo using Nat.strongRecOn generalizing as lo hi with
  | _ m ih =>
    rw [Array.qsort.sort, Array.qsort.sort]
    by_cases h : lo < hi
    · simp only [h, dite_true, qpartition_map]
      have hmid := (Array.qpartition as (fun a b => lt (f a) (f b)) lo hi w hlo hhi).1.2
      by_cases g : (Array.qpartition as (fun a b => lt (f a) (f b)) lo hi w hlo hhi).1.val ≥ hi
      · simp only [g, dite_true]
      · simp only [g, dite_false]
        rw [ih _ (by omega) _ lo _ _ _ _ rfl, ih _ (by omega) _ _ hi _ _ _ rfl]
    · simp only [h, dite_false]

theorem qsort_sort_congr (lt : β → β → Bool) {n m : Nat} (h : n = m) (v : Vector β n) (v' : Vector β m) (e : v.toArray = v'.toArray) (lo hi : Nat) (w hlo hhi hlo' hhi') :
    (Array.qsort.sort lt v lo hi w hlo hhi).toArray = (Array.qsort.sort lt v' lo hi w hlo' hhi').toArray := by
  subst h
  obtain rfl : v = v' := Vector.toArray_inj.1 e
  rfl

/-- **`Array.qsort` can't tell what else its elements are than what `lt` asks of them.** -/
theorem qsort_map (f : α → β) (lt : β → β → Bool) (as : Array α) : (as.map f).qsort lt = (as.qsort fun a b => lt (f a) (f b)).map f := by
  unfold Array.qsort
  by_cases h : as.size = 0
  · simp [h]
  · have h' : (as.map f).size ≠ 0 := by simpa using h
    simp only [h, h', dite_false]
    rw [← Vector.toArray_map, ← qsort_sort_map]
    simp only [Array.size_map]
    exact qsort_sort_congr lt (by simp) _ _ (by simp) _ _ _ _ _ _ _
end

/-! ## Lean's -/

/-- `children.qsort fun c₁ c₂ => c₁.key.hash < c₂.key.hash` -/
def sorted (hash : N → UInt64) (children : List (Tree N α)) : List (Tree N α) :=
  (children.toArray.qsort fun a b => hash a.key < hash b.key).toList

/-- `ConstTrie.Builder`. (`seen` is a set.) -/
structure Builder (N α : Type) where
  values : N → Option α := fun _ => none
  seen : List N := []
  children : N → List N := fun _ => []

/-- `Builder.addName` -/
def Builder.addName (S : Names N) (b : Builder N α) (cur : N) : Builder N α :=
  if _h : cur ≠ S.root ∧ cur ∉ b.seen then
    Builder.addName S { b with
      seen := cur :: b.seen
      children := fun p => if p = S.up cur then b.children p ++ [cur] else b.children p } (S.up cur)
  else b
termination_by S.parts cur
decreasing_by have := S.parts_up cur _h.1; omega

/-- `ofArrays.go` -/
def go (S : Names N) (b : Builder N α) : List (N × α) → Builder N α
  | [] => b
  | (n, v) :: named => go S (Builder.addName S { b with values := fun m => if m = n then some v else b.values m } n) named

/-- `Builder.toTrie` -/
def Builder.toTrie (sort : List (Tree N α) → List (Tree N α)) (b : Builder N α) : Nat → N → Tree N α
  | 0, key => .mk key (b.values key) []
  | fuel + 1, key => .mk key (b.values key) (sort ((b.children key).map (b.toTrie sort fuel)))

/-- `depthBound` -/
def depthBound (S : Names N) (names : List N) : Nat := names.foldl (fun d n => max d (S.parts n)) 0

/-- `ConstTrie.ofArrays` -/
def ofArrays (S : Names N) (hash : N → UInt64) (named : List (N × α)) : Tree N α :=
  (go S {} named).toTrie (sorted hash) (depthBound S (named.map (·.1))) S.root

/-! ## Ours -/

/-- The names from `cur` up to the first one that's in `nodes`, which isn't one of them. (The anonymous name is in there from the start.) -/
def new (S : Names K) (nodes : List K) (cur : K) : List K :=
  if _h : cur ≠ S.root ∧ cur ∉ nodes then cur :: new S nodes (S.up cur) else []
termination_by S.parts cur
decreasing_by have := S.parts_up cur _h.1; omega

/-- `nodes` with `cur` and what it lacks of its prefixes, these before it. -/
def come (S : Names K) (nodes : List K) (cur : K) : List K := nodes ++ (new S nodes cur).reverse

/-- All that are named, one after the other: the nodes' names, and each one's value. -/
def comes (S : Names K) : List K × (K → Option α) → List (K × α) → List K × (K → Option α)
  | s, [] => s
  | (nodes, val), (n, v) :: named => comes S (come S nodes n, fun m => if m = n then some v else val m) named

/-- Children by their hashes. -/
def byHash (children : List (UInt64 × Tree N α)) : List (Tree N α) := (children.toArray.qsort fun a b => a.1 < b.1).toList.map (·.2)

/-- The pass from the end of these on: for each name its children among them, in their order, each with its hash and its tree. -/
def makes (S : Names K) (hash : K → UInt64) (obj : K → N) (val : K → Option α) : List K → K → List (UInt64 × Tree N α)
  | [] => fun _ => []
  | k :: nodes =>
    let below := makes S hash obj val nodes
    fun p => if p = S.up k then (hash k, .mk (obj k) (val k) (byHash (below k))) :: below p else below p

/-- `tree_of` -/
def ours (S : Names K) (hash : K → UInt64) (obj : K → N) (named : List (K × α)) : Tree N α :=
  let s := comes S ([S.root], fun _ => none) named
  .mk (obj S.root) (s.2 S.root) (byHash (makes S hash obj s.2 s.1.tail S.root))

omit [DecidableEq N] in
/-- Sorted by their hashes, places give the order that the trees have. -/
theorem byHash_eq (hash : N → UInt64) (ts : List (Tree N α)) : byHash (ts.map fun t => (hash t.key, t)) = sorted hash ts := by
  have : (ts.map fun t => (hash t.key, t)).toArray = ts.toArray.map fun t => (hash t.key, t) := by simp
  rw [byHash, this, qsort_map (fun t : Tree N α => (hash t.key, t)) (fun a b => decide (a.1 < b.1))]
  simp [sorted, Function.comp_def]

/-! ## The list -/

section
variable (S : Names K)

theorem mem_new {nodes : List K} {cur x : K} (h : x ∈ new S nodes cur) : x ≠ S.root ∧ x ∉ nodes ∧ S.parts x ≤ S.parts cur := by
  induction hp : S.parts cur using Nat.strongRecOn generalizing cur with
  | _ n ih =>
    rw [new] at h
    split at h
    · next c =>
      have hu := S.parts_up cur c.1
      cases h with
      | head => exact ⟨c.1, c.2, by omega⟩
      | tail _ h => have := ih _ (by omega) h rfl; exact ⟨this.1, this.2.1, by omega⟩
    · cases h

/-- Each name's prefix comes before it. -/
def UpFirst (nodes : List K) : Prop := ∀ a x b, nodes = a ++ x :: b → x ≠ S.root → S.up x ∈ a

/-- The names of `new` are each the prefix of the one before, and the last one's prefix is in `nodes`. -/
theorem new_chain {nodes : List K} (hr : S.root ∈ nodes) (cur : K) :
    ∀ a x b, new S nodes cur = a ++ x :: b → (b = [] ∧ S.up x ∈ nodes) ∨ ∃ b', b = S.up x :: b' := by
  induction hp : S.parts cur using Nat.strongRecOn generalizing cur with
  | _ n ih =>
    intro a x b h
    rw [new] at h
    split at h
    · next c =>
      have hu := S.parts_up cur c.1
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [new]
        split
        · exact .inr ⟨_, rfl⟩
        · next d =>
          refine .inl ⟨rfl, ?_⟩
          by_cases e : S.up cur = S.root
          · rw [e]; exact hr
          · exact Classical.byContradiction fun g => d ⟨e, g⟩
      | cons y a =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih _ (by omega) (S.up cur) rfl a x b h.2
    · simp at h

theorem nodup_new {nodes : List K} (cur : K) : (new S nodes cur).Nodup := by
  induction hp : S.parts cur using Nat.strongRecOn generalizing cur with
  | _ n ih =>
    rw [new]
    split
    · next c =>
      have hu := S.parts_up cur c.1
      refine List.nodup_cons.2 ⟨fun h => ?_, ih _ (by omega) _ rfl⟩
      have := (mem_new S h).2.2; omega
    · exact List.nodup_nil

/-- What holds of the list after each name. -/
structure Fine (nodes : List K) : Prop where
  root : ∃ rest, nodes = S.root :: rest
  nodup : nodes.Nodup
  first : UpFirst S nodes

theorem Fine.come {nodes : List K} (h : Fine S nodes) (cur : K) : Fine S (come S nodes cur) := by
  obtain ⟨rest, hr⟩ := h.root
  have hroot : S.root ∈ nodes := by rw [hr]; exact List.mem_cons_self
  refine ⟨⟨rest ++ (new S nodes cur).reverse, by simp [TreesByRows.come, hr]⟩, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨h.nodup, List.pairwise_reverse.2 ((nodup_new S cur).imp Ne.symm), ?_⟩
    intro a ha b hb e
    exact (mem_new S (List.mem_reverse.1 hb)).2.1 (e ▸ ha)
  · intro a x b e hx
    rcases List.append_eq_append_iff.1 e with ⟨a', ha, hb⟩ | ⟨b', ha, hb⟩
    · -- `x` is one of the new ones
      have hn : new S nodes cur = b.reverse ++ x :: a'.reverse := by
        have := congrArg List.reverse hb; simpa using this
      rw [ha]
      rcases new_chain S hroot cur _ _ _ hn with ⟨h1, h2⟩ | ⟨b'', h2⟩
      · exact List.mem_append_left _ h2
      · refine List.mem_append_right _ (List.mem_reverse.1 ?_)
        rw [h2]; exact List.mem_cons_self
    · cases b' with
      | nil =>
        have hn : new S nodes cur = b.reverse ++ x :: [] := by
          have := congrArg List.reverse hb; simpa using this.symm
        simp only [List.append_nil] at ha
        subst ha
        rcases new_chain S hroot cur _ _ _ hn with ⟨_, h2⟩ | ⟨b'', h2⟩
        · exact h2
        · cases h2
      | cons y b' =>
        simp only [List.cons_append, List.cons.injEq] at hb
        obtain ⟨rfl, _⟩ := hb
        exact h.first a x b' ha hx

theorem mem_come {nodes : List K} (cur x : K) (h : x ∈ nodes) : x ∈ come S nodes cur := List.mem_append_left _ h

omit [DecidableEq K] in
theorem Fine.closed {nodes : List K} (h : Fine S nodes) {x : K} (hx : x ∈ nodes) (hr : x ≠ S.root) : S.up x ∈ nodes := by
  obtain ⟨a, b, e⟩ := List.append_of_mem hx
  rw [e]; exact List.mem_append_left _ (h.first a x b e hr)

theorem self_mem_come {nodes : List K} (h : Fine S nodes) (cur : K) : cur ∈ come S nodes cur := by
  by_cases c : cur ≠ S.root ∧ cur ∉ nodes
  · refine List.mem_append_right _ (List.mem_reverse.2 ?_)
    rw [new, dite_eq_left c]; exact List.mem_cons_self
  · refine List.mem_append_left _ ?_
    by_cases e : cur = S.root
    · obtain ⟨rest, hr⟩ := h.root; rw [e, hr]; exact List.mem_cons_self
    · exact Classical.byContradiction fun g => c ⟨e, g⟩

/-- At most one of the new ones has a name as its prefix. -/
theorem new_one_below {nodes : List K} (cur p : K) :
    ((new S nodes cur).filter fun x => S.up x = p).reverse = (new S nodes cur).filter fun x => S.up x = p := by
  have one : ((new S nodes cur).filter fun x => S.up x = p).length ≤ 1 := by
    induction hp : S.parts cur using Nat.strongRecOn generalizing cur with
    | _ n ih =>
      rw [new]
      split
      · next c =>
        have hu := S.parts_up cur c.1
        by_cases e : S.up cur = p
        · have none : ((new S nodes (S.up cur)).filter fun x => S.up x = p) = [] := by
            refine List.filter_eq_nil_iff.2 fun x hx => ?_
            have hx := mem_new S hx
            have := S.parts_up x hx.1
            simp only [decide_eq_true_eq]
            intro g; rw [g, ← e] at this; omega
          rw [List.filter_cons_of_pos (by simpa using e), none]; simp
        · rw [List.filter_cons_of_neg (by simpa using e)]
          exact ih _ (by omega) _ rfl
      · simp
  generalize ((new S nodes cur).filter fun x => S.up x = p) = l at one
  match l, one with
  | [], _ => rfl
  | [_], _ => rfl

end

/-! ## Lean's tables say what the list says -/

/-- The children of `p` among these, in their order. -/
def below (S : Names K) (nodes : List K) (p : K) : List K := nodes.filter fun x => x ≠ S.root ∧ S.up x = p

section
variable (S : Names N)

structure Says (b : Builder N α) (nodes : List N) : Prop where
  seen : ∀ n, n ∈ nodes ↔ n = S.root ∨ n ∈ b.seen
  children : ∀ p, b.children p = below S nodes p

theorem new_congr {nodes nodes' : List N} (cur : N) (h : ∀ x, S.parts x ≤ S.parts cur → (x ∈ nodes ↔ x ∈ nodes')) :
    new S nodes cur = new S nodes' cur := by
  induction hp : S.parts cur using Nat.strongRecOn generalizing cur with
  | _ n ih =>
    rw [new, new.eq_def S nodes']
    by_cases c : cur ≠ S.root ∧ cur ∉ nodes
    · have hu := S.parts_up cur c.1
      have c' : cur ≠ S.root ∧ cur ∉ nodes' := ⟨c.1, fun g => c.2 ((h cur (Nat.le_refl _)).2 g)⟩
      rw [dite_eq_left c, dite_eq_left c', ih _ (by omega) (S.up cur) (fun x hx => h x (by omega)) rfl]
    · have c' : ¬(cur ≠ S.root ∧ cur ∉ nodes') := fun g => c ⟨g.1, fun k => g.2 ((h cur (Nat.le_refl _)).1 k)⟩
      rw [dite_eq_right c, dite_eq_right c']

/-- `addName`'s steps, all at once. -/
theorem addName_eq (b : Builder N α) (cur : N) (nodes : List N) (h : ∀ n, n ∈ nodes ↔ n = S.root ∨ n ∈ b.seen) :
    (b.addName S cur).values = b.values ∧ (∀ n, n ∈ (b.addName S cur).seen ↔ n ∈ new S nodes cur ∨ n ∈ b.seen) ∧
    ∀ p, (b.addName S cur).children p = b.children p ++ (new S nodes cur).filter fun x => S.up x = p := by
  induction hp : S.parts cur using Nat.strongRecOn generalizing cur b nodes with
  | _ n ih =>
    rw [Builder.addName, new]
    by_cases c : cur ≠ S.root ∧ cur ∉ b.seen
    · have hu := S.parts_up cur c.1
      have c' : cur ≠ S.root ∧ cur ∉ nodes := ⟨c.1, fun g => ((h cur).1 g).elim c.1 c.2⟩
      rw [dite_eq_left c, dite_eq_left c']
      have same : new S nodes (S.up cur) = new S (cur :: nodes) (S.up cur) := by
        refine new_congr S _ fun x hx => ⟨List.mem_cons_of_mem _, fun g => ?_⟩
        cases g with
        | head => omega
        | tail _ g => exact g
      have := ih _ (by omega) { b with
          seen := cur :: b.seen
          children := fun p => if p = S.up cur then b.children p ++ [cur] else b.children p } (S.up cur) (cur :: nodes)
        (fun n => by simp only [List.mem_cons, h]; exact ⟨fun g => by rcases g with g | g | g <;> simp [g], fun g => by rcases g with g | g | g <;> simp [g]⟩) rfl
      obtain ⟨h1, h2, h3⟩ := this
      refine ⟨h1, fun n => ?_, fun p => ?_⟩
      · rw [h2, same]; simp only [List.mem_cons]
        exact ⟨fun g => by rcases g with g | g | g <;> simp [g], fun g => by rcases g with (g | g) | g <;> simp [g]⟩
      · rw [h3, same]
        by_cases e : S.up cur = p
        · subst e; simp
        · rw [List.filter_cons_of_neg (by simpa using e)]; simp [Ne.symm e]
    · have c' : ¬(cur ≠ S.root ∧ cur ∉ nodes) := fun g => c ⟨g.1, fun k => g.2 ((h cur).2 (.inr k))⟩
      rw [dite_eq_right c, dite_eq_right c']
      simp

/-- A name more, in both. -/
theorem Says.come {b : Builder N α} {nodes : List N} (h : Says S b nodes) (values : N → Option α) (cur : N) :
    Says S (Builder.addName S { b with values := values } cur) (come S nodes cur) ∧ (Builder.addName S { b with values := values } cur).values = values := by
  obtain ⟨h1, h2, h3⟩ := addName_eq S { b with values := values } cur nodes h.seen
  refine ⟨⟨fun n => ?_, fun p => ?_⟩, h1⟩
  · rw [TreesByRows.come, List.mem_append, List.mem_reverse, h2, h.seen]
    exact ⟨fun g => by rcases g with (g | g) | g <;> simp [g], fun g => by rcases g with g | g | g <;> simp [g]⟩
  · rw [h3, h.children, below, TreesByRows.come, below, List.filter_append, List.filter_reverse]
    congr 1
    have : ((new S nodes cur).filter fun x => decide (x ≠ S.root ∧ S.up x = p)) = (new S nodes cur).filter fun x => S.up x = p := by
      refine List.filter_congr fun x hx => ?_
      have := (mem_new S hx).1
      simp [this]
    rw [this, new_one_below]

end

/-! ## By rows -/

/-- `obj`: which name each row is; `hashK`: the hash that goes with it. -/
structure Rows (R : Names K) (S : Names N) (obj : K → N) (hashK : K → UInt64) (hash : N → UInt64) : Prop where
  hashes : ∀ k, hashK k = hash (obj k)
  root : obj R.root = S.root
  /-- The anonymous name is the first row alone. -/
  only : ∀ k, obj k = S.root → k = R.root
  up : ∀ k, k ≠ R.root → obj (R.up k) = S.up (obj k)

/-- No two of these are one name. -/
def OneEach (obj : K → N) (nodes : List K) : Prop := ∀ a ∈ nodes, ∀ b ∈ nodes, obj a = obj b → a = b

section
variable {R : Names K} {S : Names N} {obj : K → N} {hashK : K → UInt64} {hash : N → UInt64} (h : Rows R S obj hashK hash)
include h

omit [DecidableEq N] in
theorem parts_obj (k : K) : S.parts (obj k) = R.parts k := by
  induction hp : R.parts k using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases e : k = R.root
    · rw [e, h.root, S.parts_root, ← hp, e, R.parts_root]
    · have h1 := R.parts_up k e
      have h2 := S.parts_up (obj k) fun g => e (h.only k g)
      have := ih _ (by omega) (R.up k) rfl
      rw [h2, ← h.up k e, this]; omega

theorem new_obj {F nodes : List K} (one : OneEach obj F) (hn : ∀ x ∈ nodes, x ∈ F) (cur : K) (hc : ∀ x ∈ new R nodes cur, x ∈ F) :
    (new R nodes cur).map obj = new S (nodes.map obj) (obj cur) := by
  induction hp : R.parts cur using Nat.strongRecOn generalizing cur with
  | _ n ih =>
    rw [new.eq_def S]
    by_cases c : cur ≠ R.root ∧ cur ∉ nodes
    · have hu := R.parts_up cur c.1
      have e : new R nodes cur = cur :: new R nodes (R.up cur) := by rw [new, dite_eq_left c]
      rw [e] at hc
      have c' : obj cur ≠ S.root ∧ obj cur ∉ nodes.map obj := by
        refine ⟨fun g => c.1 (h.only _ g), fun g => ?_⟩
        obtain ⟨k, hk, g⟩ := List.mem_map.1 g
        exact c.2 (one k (hn k hk) cur (hc cur List.mem_cons_self) g ▸ hk)
      rw [dite_eq_left c', e, List.map_cons, ih _ (by omega) (R.up cur) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) rfl, h.up cur c.1]
    · have c' : ¬(obj cur ≠ S.root ∧ obj cur ∉ nodes.map obj) := fun g =>
        c ⟨fun e => g.1 (e ▸ h.root), fun k => g.2 (List.mem_map_of_mem k)⟩
      rw [dite_eq_right c', new, dite_eq_right c, List.map_nil]

theorem come_obj {F nodes : List K} (one : OneEach obj F) (cur : K) (hc : ∀ x ∈ come R nodes cur, x ∈ F) :
    (come R nodes cur).map obj = come S (nodes.map obj) (obj cur) := by
  have := new_obj h one (fun x hx => hc x (List.mem_append_left _ hx)) cur fun x hx => hc x (List.mem_append_right _ (List.mem_reverse.2 hx))
  simp [come, ← this]

end

theorem comes_mono (S : Names K) (named : List (K × α)) (s : List K × (K → Option α)) {x : K} (hx : x ∈ s.1) : x ∈ (comes S s named).1 := by
  induction named generalizing s with
  | nil => exact hx
  | cons nv named ih => exact ih _ (mem_come S _ _ hx)

theorem comes_fine (S : Names K) (named : List (K × α)) (s : List K × (K → Option α)) (hs : Fine S s.1) : Fine S (comes S s named).1 := by
  induction named generalizing s with
  | nil => exact hs
  | cons nv named ih => exact ih _ (hs.come S _)

/-- No name in the list has more parts than one that was named. -/
theorem comes_parts (S : Names K) (named : List (K × α)) (s : List K × (K → Option α)) {x : K} (hx : x ∈ (comes S s named).1) :
    x ∈ s.1 ∨ ∃ nv ∈ named, S.parts x ≤ S.parts nv.1 := by
  induction named generalizing s with
  | nil => exact .inl hx
  | cons nv named ih =>
    rcases ih _ hx with h | ⟨m, hm, h⟩
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · exact .inr ⟨nv, List.mem_cons_self, (mem_new S (List.mem_reverse.1 h)).2.2⟩
    · exact .inr ⟨m, List.mem_cons_of_mem _ hm, h⟩

section
variable {R : Names K} {S : Names N} {obj : K → N} {hashK : K → UInt64} {hash : N → UInt64} (h : Rows R S obj hashK hash)
include h

/-- After all that are named, Lean's tables and the list say the same. -/
theorem comes_says (named : List (K × α)) (s : List K × (K → Option α)) (b : Builder N α)
    (one : OneEach obj (comes R s named).1) (hb : Says S b (s.1.map obj)) (hv : ∀ k ∈ (comes R s named).1, b.values (obj k) = s.2 k) (hf : Fine R s.1) :
    let b' := go S b (named.map fun nv => (obj nv.1, nv.2))
    let s' := comes R s named
    Says S b' (s'.1.map obj) ∧ ∀ k ∈ s'.1, b'.values (obj k) = s'.2 k := by
  induction named generalizing s b with
  | nil => exact ⟨hb, hv⟩
  | cons nv named ih =>
    obtain ⟨n, v⟩ := nv
    have hin : ∀ x ∈ come R s.1 n, x ∈ (comes R s ((n, v) :: named)).1 := fun x hx => comes_mono R named (come R s.1 n, _) hx
    have step := hb.come S (fun m => if m = obj n then some v else b.values m) (obj n)
    rw [← come_obj h one n hin] at step
    refine ih (come R s.1 n, fun m => if m = n then some v else s.2 m) _ one step.1 (fun k hk => ?_) (hf.come R n)
    rw [step.2]
    by_cases e : k = n
    · simp [e]
    · have : obj k ≠ obj n := fun g => e (one k hk n (hin n (self_mem_come R hf n)) g)
      simp [e, this, hv k hk]

/-- The children of a row, by their names. -/
theorem below_obj {nodes : List K} (one : OneEach obj nodes) (hf : Fine R nodes) {k : K} (hk : k ∈ nodes) :
    (below R nodes k).map obj = below S (nodes.map obj) (obj k) := by
  rw [below, below, List.filter_map]
  congr 1
  refine List.filter_congr fun x hx => ?_
  have : (x ≠ R.root ∧ R.up x = k) ↔ (obj x ≠ S.root ∧ S.up (obj x) = obj k) := by
    refine ⟨fun g => ⟨fun e => g.1 (h.only _ e), by rw [← h.up x g.1, g.2]⟩, fun g => ?_⟩
    have hr : x ≠ R.root := fun e => g.1 (e ▸ h.root)
    exact ⟨hr, one _ (hf.closed R hx hr) _ hk (by rw [h.up x hr, g.2])⟩
  simp [this]

end

/-! ## The pass from the end -/

/-- A name's children come after it. -/
theorem below_after (S : Names K) {a b : List K} {k : K} (hf : Fine S (a ++ k :: b)) : below S (a ++ k :: b) k = below S b k := by
  have none : below S (a ++ [k]) k = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx g => ?_
    simp only [decide_eq_true_eq] at g
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a1, a2, e⟩ := List.append_of_mem hx
      have := hf.first a1 x (a2 ++ k :: b) (by simp [e]) g.1
      rw [g.2] at this
      have nd := hf.nodup
      rw [e] at nd
      have := (List.nodup_append.1 nd).2.2 k (List.mem_append_left _ this) k List.mem_cons_self
      exact this rfl
    · have := List.mem_singleton.1 hx
      have h1 := S.parts_up x g.1
      rw [g.2, this] at h1; omega
  have : a ++ k :: b = (a ++ [k]) ++ b := by simp
  rw [this, below, List.filter_append]
  exact (congrArg (· ++ below S b k) none).trans (List.nil_append _)

omit [DecidableEq N] in
theorem le_depthBound (S : Names N) (names : List N) (n : N) (hn : n ∈ names) : S.parts n ≤ depthBound S names := by
  have up : ∀ (names : List N) d, d ≤ names.foldl (fun d n => max d (S.parts n)) d := by
    intro names
    induction names with
    | nil => intro d; exact Nat.le_refl _
    | cons m names ih => intro d; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have all : ∀ (names : List N) d, n ∈ names → S.parts n ≤ names.foldl (fun d n => max d (S.parts n)) d := by
    intro names
    induction names with
    | nil => intro _ h; cases h
    | cons m names ih =>
      intro d h
      cases h with
      | head => exact Nat.le_trans (Nat.le_max_right _ _) (up names _)
      | tail _ h => exact ih _ h
  exact all names 0 hn

omit [DecidableEq N] in
theorem sorted_nil (hash : N → UInt64) : sorted hash ([] : List (Tree N α)) = [] := by simp [sorted, Array.qsort]

omit [DecidableEq N] in
theorem key_toTrie (sort : List (Tree N α) → List (Tree N α)) (b : Builder N α) (fuel : Nat) (key : N) : (b.toTrie sort fuel key).key = key := by
  cases fuel <;> rfl

section
variable {R : Names K} {S : Names N} {obj : K → N} {hashK : K → UInt64} {hash : N → UInt64} (h : Rows R S obj hashK hash)
variable {nodes : List K} (one : OneEach obj nodes) (hf : Fine R nodes) {b : Builder N α} (hb : Says S b (nodes.map obj))
variable {val : K → Option α} (hv : ∀ k ∈ nodes, b.values (obj k) = val k) {d : Nat} (hd : ∀ k ∈ nodes, R.parts k ≤ d)
include h one hf hb hv hd

/-- One node, made of its children as Lean makes them. -/
theorem node {a c : List K} {k : K} (e : nodes = a ++ k :: c) :
    Tree.mk (obj k) (val k) (byHash ((below R c k).map fun x => (hashK x, b.toTrie (sorted hash) (d - R.parts x) (obj x)))) =
      b.toTrie (sorted hash) (d - R.parts k) (obj k) := by
  have pairs : ((below R c k).map fun x => (hashK x, b.toTrie (sorted hash) (d - R.parts x) (obj x))) =
      ((below R c k).map fun x => b.toTrie (sorted hash) (d - R.parts x) (obj x)).map fun t => (hash t.key, t) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp [h.hashes, key_toTrie]
  rw [pairs, byHash_eq]
  have hk : k ∈ nodes := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
  have hc : below R nodes k = below R c k := by subst e; exact below_after R hf
  have hp : ∀ x ∈ below R c k, R.parts x = R.parts k + 1 ∧ R.parts x ≤ d := by
    intro x hx
    rw [← hc] at hx
    obtain ⟨hx, g⟩ := List.mem_filter.1 hx
    simp only [decide_eq_true_eq] at g
    exact ⟨by rw [R.parts_up x g.1, g.2], hd x hx⟩
  match hm : d - R.parts k with
  | 0 =>
    have : below R c k = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by have := hp x hx; have := hd k hk; omega
    rw [this, List.map_nil, sorted_nil, Builder.toTrie, hv k hk]
  | m + 1 =>
    rw [Builder.toTrie, hv k hk, hb.children, ← below_obj h one hf hk, hc, List.map_map]
    congr 2
    refine List.map_congr_left fun x hx => ?_
    have := hp x hx
    simp only [Function.comp_apply]
    congr 1; omega

theorem makes_eq (a c : List K) (e : nodes = a ++ c) (hr : R.root ∉ c) (p : K) :
    makes R hashK obj val c p = (below R c p).map fun x => (hashK x, b.toTrie (sorted hash) (d - R.parts x) (obj x)) := by
  induction c generalizing a p with
  | nil => rfl
  | cons k c ih =>
    have hk : k ≠ R.root := fun g => hr (g ▸ List.mem_cons_self)
    have ih := ih (a ++ [k]) (by simp [e]) (fun g => hr (List.mem_cons_of_mem _ g))
    rw [makes]
    by_cases g : p = R.up k
    · have : below R (k :: c) p = k :: below R c p := by rw [below, List.filter_cons_of_pos (by simp [hk, g])]; rfl
      rw [this, List.map_cons, ← node h one hf hb hv hd e]
      simp only [g, ite_true, ih]
    · have : below R (k :: c) p = below R c p := by rw [below, List.filter_cons_of_neg (by simp [Ne.symm g])]; rfl
      rw [this]
      simp only [g, ite_false, ih]

end

/-! ## All of it -/

omit [DecidableEq K] in
theorem fine_root (S : Names K) : Fine S [S.root] := by
  refine ⟨⟨[], rfl⟩, by simp, fun a x b e hx => ?_⟩
  cases a with
  | nil => simp at e; exact absurd e.1.symm hx
  | cons y a => simp at e

/-- **The tree by rows is the one that Lean makes of the names,** if no two of the list's rows are one name. -/
theorem by_rows {R : Names K} {S : Names N} {obj : K → N} {hashK : K → UInt64} {hash : N → UInt64} (h : Rows R S obj hashK hash) (named : List (K × α))
    (one : OneEach obj (comes R ([R.root], fun _ => none) named).1) :
    ours R hashK obj named = ofArrays S hash (named.map fun nv => (obj nv.1, nv.2)) := by
  have hf := comes_fine R named ([R.root], fun _ => none) (fine_root R)
  have start : Says S ({} : Builder N α) ([R.root].map obj) := by
    refine ⟨fun n => by simp [h.root], fun p => ?_⟩
    simp [below, h.root]
  obtain ⟨hb, hv⟩ := comes_says h named ([R.root], fun _ => none) {} one start (fun _ _ => rfl) (fine_root R)
  have hd : ∀ k ∈ (comes R ([R.root], fun _ => none) named).1, R.parts k ≤ depthBound S ((named.map fun nv => (obj nv.1, nv.2)).map (·.1)) := by
    intro k hk
    rcases comes_parts R named _ hk with g | ⟨nv, hn, g⟩
    · have := List.mem_singleton.1 g
      rw [this, R.parts_root]; exact Nat.zero_le _
    · refine Nat.le_trans g ?_
      rw [← parts_obj h nv.1]
      exact le_depthBound S _ _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨nv, hn, rfl⟩, rfl⟩)
  obtain ⟨rest, e⟩ := hf.root
  have hr : R.root ∉ rest := fun g => by have := hf.nodup; rw [e] at this; exact (List.nodup_cons.1 this).1 g
  have := makes_eq h one hf hb hv hd [R.root] rest e hr R.root
  rw [ours, ofArrays]
  simp only [e, List.tail_cons]
  rw [this, node h one hf hb hv hd (a := []) (c := rest) e, h.root, R.parts_root, Nat.sub_zero]

omit [DecidableEq N] in
/-- **If two rows of the list are one name, then two children of one node are:** that's where the reader looks for them. -/
theorem no_twins {R : Names K} {S : Names N} {obj : K → N} {hashK : K → UInt64} {hash : N → UInt64} (h : Rows R S obj hashK hash) {nodes : List K} (hf : Fine R nodes)
    (twins : ∀ x ∈ nodes, ∀ y ∈ nodes, x ≠ R.root → y ≠ R.root → R.up x = R.up y → obj x = obj y → x = y) : OneEach obj nodes := by
  intro a ha
  induction hp : R.parts a using Nat.strongRecOn generalizing a with
  | _ n ih =>
    intro b hb e
    by_cases ra : a = R.root
    · exact ra ▸ (h.only b (by rw [← e, ra, h.root])).symm
    · have rb : b ≠ R.root := fun g => ra (h.only a (by rw [e, g, h.root]))
      have hu := R.parts_up a ra
      exact twins a ha b hb ra rb (ih _ (by omega) _ (hf.closed R ha ra) rfl _ (hf.closed R hb rb) (by rw [h.up a ra, h.up b rb, e])) e

/-- Of names by their objects, where one name is one key. -/
theorem by_objects (S : Names N) (hash : N → UInt64) (named : List (N × α)) : ours S hash id named = ofArrays S hash named := by
  have := by_rows (R := S) (S := S) (obj := id) (hashK := hash) (hash := hash) ⟨fun _ => rfl, rfl, fun _ => id, fun _ _ => rfl⟩ named fun _ _ _ _ => id
  simpa using this

namespace Controls

/-- Names as lists of numbers, the last part first. -/
def lists : Names (List Nat) where
  root := []
  up := List.tail
  parts := List.length
  parts_root := rfl
  parts_up n h := by cases n with
    | nil => exact absurd rfl h
    | cons _ _ => rfl

def keys : Tree N α → List N
  | .mk _ _ below => below.map (·.key)

omit [DecidableEq N] in
/-- Lean's sort of two that are alike: they change places. -/
theorem byHash_two (h : UInt64) (a b : Tree N α) : byHash [(h, a), (h, b)] = [b, a] := by
  simp [byHash, Array.qsort, Array.qsort.sort, Array.qpartition, Array.qpartition.loop]

omit [DecidableEq N] in
theorem sorted_two (hash : N → UInt64) (a b : Tree N α) (h : hash a.key = hash b.key) : sorted hash [a, b] = [b, a] := by
  simp [← byHash_eq, h, byHash_two]

omit [DecidableEq N] in
theorem byHash_one (h : UInt64 × Tree N α) : byHash [h] = [h.2] := by simp [byHash, Array.qsort, Array.qsort.sort]

omit [DecidableEq N] in
theorem sorted_one (hash : N → UInt64) (a : Tree N α) : sorted hash [a] = [a] := by simp [← byHash_eq, byHash_one]

/-- Of two names with one hash the one that came later comes first: the names in another order have another tree. -/
theorem the_order_counts :
    keys (ofArrays lists (fun _ => 7) [([1], ()), ([2], ())]) = [[2], [1]] ∧ keys (ofArrays lists (fun _ => 7) [([2], ()), ([1], ())]) = [[1], [2]] := by
  simp [keys, Tree.key, ofArrays, go, Builder.addName, Builder.toTrie, depthBound, lists, sorted_two]

/-- Two rows for one name are two children of the root, where Lean has one. -/
theorem two_rows_for_a_name :
    keys (ours lists (fun _ => 7) (fun k : List Nat => k.map (· % 10)) [([1], ()), ([11], ())]) = [[1], [1]] ∧
      keys (ofArrays lists (fun _ => 7) [([1], ()), ([1], ())]) = [[1]] := by
  constructor
  · simp [keys, Tree.key, ours, comes, come, new, makes, lists, byHash_two]
  · simp [keys, Tree.key, ofArrays, go, Builder.addName, Builder.toTrie, depthBound, lists, sorted_one]

end Controls

end TreesByRows

#print axioms TreesByRows.qsort_map
#print axioms TreesByRows.by_rows
#print axioms TreesByRows.no_twins
#print axioms TreesByRows.by_objects
#print axioms TreesByRows.Controls.the_order_counts
#print axioms TreesByRows.Controls.two_rows_for_a_name

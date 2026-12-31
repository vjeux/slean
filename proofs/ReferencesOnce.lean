import Std.Data.HashMap.Lemmas
import Std.Data.TreeMap.Lemmas

/-!
# What a text refers to, collected once (`server/references/found.rs`, spec 023 FR2)

`findModuleRefs` (Lean/Server/References.lean) has a `Reference` for each name in the info trees. `combineIdents` says which of the identifiers
are one (`proofs/CombinedIdents.lean`). Then `dedupReferences` puts them into a hash map by identifier and place, where the first of several stays, takes them
out in the map's order and sorts them by place; those that nobody asks for are left out; and each goes into a tree map by its identifier
(`ModuleRefs.addRef`): the first that defines it becomes the definition, all that use it are the usages. `toLspModuleRefs` goes through that map once more, for the places, and for
where the declarations are that the references stand in.

The code sorts them once, by identifier, by place and by which came first, takes the first of those with one identifier and one place, and goes
through that. `lean` is Lean's way, word for word but for what nobody reads in the end, `ours` the code's, and `ours_is_lean` says that both give
the same table, entry by entry in its order, for every list of references. `decls_once` says the same of the declarations' table, into which the code puts one again
only where another one of its text was put in since.

## What's taken as given

- `Array.qsort` gives the elements that it got, in order (`sorts`), and so does Rust's `sort_unstable`. No two of the code's are equal, since each has its number, so
  it doesn't matter that a sort that isn't stable may exchange equal ones: `mergeSort` stands for it here.
- An identifier's number stands for the identifier (`Classes::number`), and its place in `Classes::in_leans_order` for its place in Lean's order, `cmp`. A name has one identifier, whoever
  asks: that goes by the name, the environment's imports and its main module, and these are what its number is kept by (`Walk::constant`, `Walk::variable`).
- Four numbers, compared one after the other, are Lean's `Ord Range`: `cmpR`.
- What Lean's `Reference` has besides (its aliases, syntax, context and info) is in no table that's made of it. What stands for the context here is the declaration around
  (`parent`): its name, and where the environment behind the command says that it is.
- The trees come in the same order, whether they're gone through while the run reports its snapshots or afterwards (`Report::say` and `getAll`), and nothing in them changes.

| here | in the code | as read |
|---|---|---|
| `Ref`: what of an info tree's node goes into the result | `ports/slean-lean/src/server/server/references/found.rs` `Walk::node` | `aa3ceb6a` |
| which nodes do: whose syntax is the text's own, and where that starts and ends | `ports/slean-lean/src/server/server/references/found.rs` `where_it_stands` | `5ee8dfb8` |
| the nodes in Lean's order, each with what's around it | `ports/slean-lean/src/server/server/references/found.rs` `Walk::visit` | `275c3d54` |
| the same: `mergeIntoOuter?` | `ports/slean-lean/src/server/server/references/found.rs` `Walk::within` | `6abd2093` |
| `Ref.ident` of a constant | `ports/slean-lean/src/server/server/references/found.rs` `Walk::constant` | `c01a84b5` |
| `Ref.ident` of a variable | `ports/slean-lean/src/server/server/references/found.rs` `Walk::variable` | `6a30e7b2` |
| `Ref.parent`, `parents` | `ports/slean-lean/src/server/server/references/found.rs` `Walk::parent` | `415b3ae8` |
| `ord`, `dedup`, `groups`, `ours`, `declsOnce` | `ports/slean-lean/src/server/server/references/found.rs` `Found::into_lsp` | `5fb272b4` |
| `keep`, and `cmp`: the order of the numbers | `ports/slean-lean/src/server/server/references/classes.rs` `Classes::in_leans_order` | `eba72d09` |
| the trees' order | `ports/slean-lean/src/elab/language/basic.rs` `Report::say` | `824b2d1e` |
| the same: each command's trees as it's reported | `ports/slean-lean/src/elab/frontend.rs` `run_frontend_with_c` | `325b7423` |
| the same: the trees that somebody has | `ports/slean-lean/src/server/server/references/found.rs` `module_refs` | `4083bbbd` |
| the same: those above an edit, and then those below it | `ports/slean-lean/src/server/server/references/moved.rs` `module_refs_with` | `4a687547` |
| each of them has nothing around it | `ports/slean-lean/src/server/server/references/found.rs` `Walk::tree` | `e6233253` |
-/

open Std

namespace ReferencesOnce

/-- A reference, as far as the result goes. -/
structure Ref (ι ρ π : Type) where
  ident : ι
  range : ρ
  isBinder : Bool
  parent : π

/-- `RefInfo` -/
structure Info (ι ρ π : Type) where
  definition : Option (Ref ι ρ π)
  usages : List (Ref ι ρ π)

variable {ι ρ π : Type}

/-! ## As Lean has it -/

/-- `RefInfo.empty` -/
def Info.empty : Info ι ρ π := ⟨none, []⟩

/-- `RefInfo.addRef` -/
def Info.addRef (i : Info ι ρ π) (r : Ref ι ρ π) : Info ι ρ π :=
  match i.definition, r.isBinder with
  | none, true => { i with definition := some r }
  | some _, true => i
  | _, false => { i with usages := i.usages ++ [r] }

section Lean

variable [BEq ι] [Hashable ι] [BEq ρ] [Hashable ρ]

/-- The key of `dedupReferences`' map, where `allowSimultaneousBinderUse` is off. -/
def key (r : Ref ι ρ π) : ι × Option Bool × ρ := (r.ident, none, r.range)

/-- `dedupReferences`' map -/
def refsByIdAndRange (refs : List (Ref ι ρ π)) : HashMap (ι × Option Bool × ρ) (Ref ι ρ π) :=
  refs.foldl (fun m r => m.alter (key r) fun
    | some r' => some r'
    | none => some r) ∅

variable (cmp : ι → ι → Ordering)

/-- `ModuleRefs.addRef` -/
def addRef (m : TreeMap ι (Info ι ρ π) cmp) (r : Ref ι ρ π) : TreeMap ι (Info ι ρ π) cmp :=
  m.alter r.ident fun
    | some i => some (i.addRef r)
    | none => some (Info.empty.addRef r)

/-- `findModuleRefs` of what `combineIdents` gives. `sort` is `qsort (·.range < ·.range)`, `keep` says which identifiers are asked for (`localVars`). -/
def lean (sort : List (Ref ι ρ π) → List (Ref ι ρ π)) (keep : ι → Bool) (refs : List (Ref ι ρ π)) : TreeMap ι (Info ι ρ π) cmp :=
  ((sort ((refsByIdAndRange refs).toList.map (·.2))).filter fun r => keep r.ident).foldl (addRef cmp) ∅

end Lean

/-! ## As the code has it -/

section Ours

variable (cmp : ι → ι → Ordering) (cmpR : ρ → ρ → Ordering)

/-- What `order.sort_unstable` goes by: the identifier, the place, and which one came first. -/
def ord (a b : Ref ι ρ π × Nat) : Ordering :=
  (cmp a.1.ident b.1.ident).then ((cmpR a.1.range b.1.range).then (compare a.2 b.2))

/-- One identifier and one place. -/
def same (a b : Ref ι ρ π × Nat) : Bool := cmp a.1.ident b.1.ident == .eq && cmpR a.1.range b.1.range == .eq

/-- `dedup_by_key`: of those next to each other that are the `same` the first stays. -/
def dedup {α : Type} (same : α → α → Bool) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if same a b then dedup same (a :: l) else a :: dedup same (b :: l)

/-- `chunk_by`: those next to each other of one identifier; the first that defines it, and all that use it. -/
def groups : List (Ref ι ρ π) → List (ι × Info ι ρ π)
  | [] => []
  | r :: l =>
    let its := r :: l.takeWhile fun a => cmp r.ident a.ident == .eq
    (r.ident, ⟨its.find? (·.isBinder), its.filter (!·.isBinder)⟩) ::
      groups (l.dropWhile fun a => cmp r.ident a.ident == .eq)
termination_by l => l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

/-- `into_lsp`, up to where the texts and places are written -/
def ours (keep : ι → Bool) (refs : List (Ref ι ρ π)) : List (ι × Info ι ρ π) :=
  let order := (refs.zipIdx.filter fun r => keep r.1.ident).mergeSort fun a b => (ord cmp cmpR a b).isLE
  groups cmp ((dedup (same cmp cmpR) order).map (·.1))

end Ours

/-! ## Two lists in one strict order, with the same members -/

theorem eq_of_strict {α : Type} {R : α → α → Prop} (no : ∀ a b, R a b → ¬ R b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: l₂, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: l₁, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: l₁, b :: l₂, p₁, p₂, h => by
    obtain ⟨a₁, p₁'⟩ := List.pairwise_cons.1 p₁
    obtain ⟨b₂, p₂'⟩ := List.pairwise_cons.1 p₂
    have e : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with e | m
      · exact e
      rcases List.mem_cons.1 ((h b).2 (by simp)) with e | m'
      · exact e.symm
      exact absurd (a₁ _ m') (no _ _ (b₂ _ m))
    subst e
    congr 1
    refine eq_of_strict no p₁' p₂' fun c => ?_
    have := h c
    simp only [List.mem_cons] at this
    constructor
    · intro m
      rcases this.1 (.inr m) with e | m'
      · subst e; exact absurd (a₁ _ m) (no _ _ (a₁ _ m))
      · exact m'
    · intro m
      rcases this.2 (.inr m) with e | m'
      · subst e; exact absurd (b₂ _ m) (no _ _ (b₂ _ m))
      · exact m'

/-! ## Lean's hash map has the first of each identifier and place -/

section

variable [BEq ι] [LawfulBEq ι] [Hashable ι] [BEq ρ] [LawfulBEq ρ] [Hashable ρ]

theorem has_the_first (refs : List (Ref ι ρ π)) (k : ι × Option Bool × ρ) :
    (refsByIdAndRange refs)[k]? = refs.find? fun r => key r == k := by
  suffices h : ∀ m : HashMap (ι × Option Bool × ρ) (Ref ι ρ π),
      (refs.foldl (fun m r => m.alter (key r) fun | some r' => some r' | none => some r) m)[k]? = m[k]?.or (refs.find? fun r => key r == k) by
    simpa [refsByIdAndRange] using h ∅
  induction refs with
  | nil => simp
  | cons r l ih =>
    intro m
    rw [List.foldl_cons, ih, HashMap.getElem?_alter, List.find?_cons]
    by_cases e : key r = k
    · subst e
      simp only [beq_self_eq_true, ite_true]
      cases m[key r]? <;> simp
    · have : (key r == k) = false := by simpa using e
      simp [this]

theorem mem_values (refs : List (Ref ι ρ π)) (r : Ref ι ρ π) :
    r ∈ (refsByIdAndRange refs).toList.map (·.2) ↔ refs.find? (fun a => key a == key r) = some r := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, a⟩, h, e⟩
    simp only at e
    subst e
    rw [HashMap.mem_toList_iff_getElem?_eq_some, has_the_first] at h
    have : key a = k := by simpa using List.find?_some h
    rwa [this]
  · exact fun h => ⟨(key r, r), by rw [HashMap.mem_toList_iff_getElem?_eq_some, has_the_first]; exact h, rfl⟩

theorem values_apart (refs : List (Ref ι ρ π)) : ((refsByIdAndRange refs).toList.map (·.2)).Pairwise fun a b => key a ≠ key b := by
  rw [List.pairwise_map]
  have h := HashMap.distinct_keys_toList (m := refsByIdAndRange refs)
  refine h.imp_of_mem fun {a b} ha hb ne e => ?_
  obtain ⟨ka, ra⟩ := a
  obtain ⟨kb, rb⟩ := b
  rw [HashMap.mem_toList_iff_getElem?_eq_some, has_the_first] at ha hb
  have ea : key ra = ka := by simpa using List.find?_some ha
  have eb : key rb = kb := by simpa using List.find?_some hb
  simp only at ne e
  rw [← ea, ← eb, e] at ne
  simp at ne

end

/-! ## Lean's tree map -/

theorem info_of (l : List (Ref ι ρ π)) (i : Info ι ρ π) :
    l.foldl Info.addRef i = ⟨i.definition.or (l.find? (·.isBinder)), i.usages ++ l.filter (!·.isBinder)⟩ := by
  induction l generalizing i with
  | nil => simp
  | cons r l ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨d, u⟩ := i
    cases d <;> cases h : r.isBinder <;> simp [Info.addRef, h]

variable {cmp : ι → ι → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]

/-- All of `l` to one identifier. -/
def its (cmp : ι → ι → Ordering) (x : ι) (l : List (Ref ι ρ π)) : List (Ref ι ρ π) := l.filter fun r => cmp r.ident x == .eq

theorem has_all (l : List (Ref ι ρ π)) (x : ι) (i : Info ι ρ π) :
    (l.foldl (addRef cmp) ∅)[x]? = some i ↔ its cmp x l ≠ [] ∧ i = ⟨(its cmp x l).find? (·.isBinder), (its cmp x l).filter (!·.isBinder)⟩ := by
  suffices h : ∀ m : TreeMap ι (Info ι ρ π) cmp, (l.foldl (addRef cmp) m)[x]? =
      if its cmp x l = [] then m[x]? else some ((its cmp x l).foldl Info.addRef (m[x]?.getD .empty)) by
    rw [h ∅]
    by_cases e : its cmp x l = []
    · simp [e]
    · simp only [e, ite_false, TreeMap.getElem?_emptyc, Option.getD_none, info_of, Info.empty, Option.none_or, List.nil_append,
        Option.some.injEq, ne_eq, not_false_eq_true, true_and]
      exact eq_comm
  induction l with
  | nil => simp [its]
  | cons r l ih =>
    intro m
    rw [List.foldl_cons, ih, addRef, TreeMap.getElem?_alter]
    by_cases e : cmp r.ident x = .eq
    · have e' : r.ident = x := LawfulEqCmp.eq_of_compare e
      subst e'
      have : its cmp r.ident (r :: l) = r :: its cmp r.ident l := by simp [its, e]
      rw [this]
      simp only [e, ite_true, reduceCtorEq, ite_false, List.foldl_cons]
      by_cases n : its cmp r.ident l = [] <;> cases h : m[r.ident]? <;> simp [n]
    · have : its cmp x (r :: l) = its cmp x l := by simp [its, e]
      simp [this, e]

/-! ## The first of those that are the same -/

theorem dedup_sublist {α : Type} (same : α → α → Bool) (l : List α) : (dedup same l).Sublist l := by
  fun_induction dedup same l with
  | case1 => exact .slnil
  | case2 => exact List.Sublist.refl _
  | case3 a b l h ih => exact ih.trans (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  | case4 a b l h ih => exact .cons_cons _ ih

theorem mem_dedup {α : Type} {same : α → α → Bool} {R : α → α → Prop} (no : ∀ a b, R a b → ¬ R b a) (trans : ∀ a b c, R a b → R b c → R a c)
    (same_trans : ∀ a b c, same a b → same b c → same a c) (between : ∀ a b c, R a b → R b c → same a c → same a b) (l : List α)
    (h : l.Pairwise R) (x : α) : x ∈ dedup same l ↔ x ∈ l ∧ ∀ y ∈ l, same y x → ¬ R y x := by
  have irr : ∀ a, ¬ R a a := fun a h => no a a h h
  fun_induction dedup same l with
  | case1 => simp
  | case2 a =>
    simp only [List.mem_singleton, forall_eq]
    exact ⟨fun e => ⟨e, fun _ => by subst e; exact irr _⟩, fun e => e.1⟩
  | case3 a b l e ih =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h ih ⊢
    obtain ⟨⟨ab, al⟩, bl, l'⟩ := h
    refine (ih ⟨al, l'⟩).trans ?_
    constructor
    · rintro ⟨m, na, nl⟩
      exact ⟨m.imp_right .inr, na, fun s r => na (same_trans _ _ _ e s) (trans _ _ _ ab r), nl⟩
    · rintro ⟨m, na, nb, nl⟩
      refine ⟨?_, na, nl⟩
      rcases m with m | m | m
      · exact .inl m
      · subst m; exact absurd ab (na e)
      · exact .inr m
  | case4 a b l e ih =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h ih ⊢
    obtain ⟨⟨ab, al⟩, bl, l'⟩ := h
    refine (or_congr_right (ih ⟨bl, l'⟩)).trans ?_
    constructor
    · rintro (m | ⟨m, nb, nl⟩)
      · subst m
        exact ⟨.inl rfl, fun _ => irr _, fun _ => no _ _ ab, fun y m _ => no _ _ (al y m)⟩
      · refine ⟨.inr m, fun s _ => e ?_, nb, nl⟩
        rcases m with m | m
        · subst m; exact s
        · exact between _ _ _ ab (bl _ m) s
    · rintro ⟨m, _, nb, nl⟩
      exact m.imp_right fun m => ⟨m, nb, nl⟩

/-! ## One after another by identifier -/

variable {cmpR : ρ → ρ → Ordering} [TransCmp cmpR] [LawfulEqCmp cmpR]

theorem takeWhile_is {α : Type} {p : α → Bool} {l : List α} (h : l.Pairwise fun a b => p b → p a) :
    l.takeWhile p = l.filter p ∧ l.dropWhile p = l.filter (!p ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨al, h⟩ := List.pairwise_cons.1 h
    obtain ⟨t, d⟩ := ih h
    cases e : p a
    · have no : ∀ b ∈ l, ¬ p b := fun b m pb => by simp [al b m pb] at e
      have : l.filter p = [] := List.filter_eq_nil_iff.2 no
      have all : l.filter (!p ·) = l := List.filter_eq_self.2 fun b m => by simpa using no b m
      simp [e, this, all]
    · simp [e, t, d]

theorem groups_are (D : List (Ref ι ρ π)) (h : D.Pairwise fun a b => (cmp a.ident b.ident).isLE) :
    (∀ x i, (x, i) ∈ groups cmp D ↔ its cmp x D ≠ [] ∧ i = ⟨(its cmp x D).find? (·.isBinder), (its cmp x D).filter (!·.isBinder)⟩) ∧
      (groups cmp D).Pairwise fun a b => cmp a.1 b.1 = .lt := by
  fun_induction groups cmp D with
  | case1 => simp [its]
  | case2 r l mine ih =>
    obtain ⟨rl, hl⟩ := List.pairwise_cons.1 h
    have parts : l.takeWhile (fun a => cmp r.ident a.ident == .eq) = l.filter (fun a => cmp r.ident a.ident == .eq) ∧
        l.dropWhile (fun a => cmp r.ident a.ident == .eq) = l.filter (fun a => !(cmp r.ident a.ident == .eq)) := by
      refine takeWhile_is (hl.imp_of_mem fun {a b} ma _ ab e => ?_)
      have e : r.ident = b.ident := LawfulEqCmp.eq_of_compare (cmp := cmp) (eq_of_beq e)
      have ra := rl a ma
      rw [e] at ra ⊢
      have := OrientedCmp.isGE_iff_isLE.2 ab
      cases c : cmp b.ident a.ident <;> simp_all
    obtain ⟨t, d⟩ := parts
    have hd : (l.dropWhile fun a => cmp r.ident a.ident == .eq).Pairwise fun a b => (cmp a.ident b.ident).isLE := hl.sublist (List.dropWhile_sublist _)
    obtain ⟨ihm, ihp⟩ := ih hd
    have other : ∀ x, cmp r.ident x ≠ .eq → its cmp x (r :: l) = its cmp x (l.dropWhile fun a => cmp r.ident a.ident == .eq) := by
      intro x ne
      have ne' : (cmp r.ident x == .eq) = false := by simpa using ne
      rw [d, its, its, List.filter_cons, ne', List.filter_filter]
      simp only [Bool.false_eq_true, ite_false]
      refine List.filter_congr fun a _ => ?_
      by_cases e : cmp a.ident x = .eq
      · have e' : a.ident = x := LawfulEqCmp.eq_of_compare e
        rw [e', ne']; simp
      · have : (cmp a.ident x == .eq) = false := by simpa using e
        simp [this]
    have own : its cmp r.ident (r :: l) = mine := by
      have : (cmp r.ident r.ident == .eq) = true := by simp
      simp only [its, List.filter_cons, this, ite_true, mine, t]
      congr 1
      refine List.filter_congr fun a _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact OrientedCmp.eq_comm
    have none_left : its cmp r.ident (l.dropWhile fun a => cmp r.ident a.ident == .eq) = [] := by
      rw [d, its, List.filter_filter, List.filter_eq_nil_iff]
      intro a _
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, not_and, ne_eq]
      exact fun e no => no (OrientedCmp.eq_comm.1 e)
    constructor
    · intro x i
      rw [List.mem_cons, ihm]
      by_cases e : cmp r.ident x = .eq
      · have e' : r.ident = x := LawfulEqCmp.eq_of_compare e
        subst e'
        rw [none_left, own]
        have : mine ≠ [] := by simp [mine]
        simp [this]
      · rw [other x e]
        have : r.ident ≠ x := fun h => e (by rw [h]; exact ReflCmp.compare_self)
        simp [Ne.symm this]
    · refine List.pairwise_cons.2 ⟨fun b mb => ?_, ihp⟩
      obtain ⟨x, i⟩ := b
      have ⟨ne, _⟩ := (ihm x i).1 mb
      obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ ne
      rw [its, d, List.filter_filter, List.mem_filter] at ma
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at ma
      have e : a.ident = x := LawfulEqCmp.eq_of_compare ma.2.1
      have := rl a ma.1
      rw [e] at this ma
      simp only
      cases c : cmp r.ident x <;> simp_all

/-! ## The order in which the code sorts -/

/-- By identifier and place -/
def byPlace (cmp : ι → ι → Ordering) (cmpR : ρ → ρ → Ordering) (a b : Ref ι ρ π) : Ordering :=
  (cmp a.ident b.ident).then (cmpR a.range b.range)

omit [TransCmp cmp] [LawfulEqCmp cmp] [TransCmp cmpR] [LawfulEqCmp cmpR] in
theorem ord_is (a b : Ref ι ρ π × Nat) : ord cmp cmpR a b = (byPlace cmp cmpR a.1 b.1).then (compare a.2 b.2) := by
  simp only [ord, byPlace]
  cases cmp a.1.ident b.1.ident <;> rfl

omit [TransCmp cmp] [LawfulEqCmp cmp] [TransCmp cmpR] [LawfulEqCmp cmpR] in
theorem same_is (a b : Ref ι ρ π × Nat) : same cmp cmpR a b = (byPlace cmp cmpR a.1 b.1 == .eq) := by
  simp only [same, byPlace]
  cases cmp a.1.ident b.1.ident <;> simp

instance : TransCmp (byPlace cmp cmpR : Ref ι ρ π → Ref ι ρ π → Ordering) :=
  have : TransCmp (fun a b : Ref ι ρ π => cmp a.ident b.ident) := { eq_swap := OrientedCmp.eq_swap, isLE_trans := TransCmp.isLE_trans }
  have : TransCmp (fun a b : Ref ι ρ π => cmpR a.range b.range) := { eq_swap := OrientedCmp.eq_swap, isLE_trans := TransCmp.isLE_trans }
  inferInstanceAs (TransCmp (compareLex (fun a b : Ref ι ρ π => cmp a.ident b.ident) fun a b => cmpR a.range b.range))

instance : TransCmp (ord cmp cmpR : Ref ι ρ π × Nat → Ref ι ρ π × Nat → Ordering) := by
  have : TransCmp (fun a b : Ref ι ρ π × Nat => byPlace cmp cmpR a.1 b.1) := { eq_swap := OrientedCmp.eq_swap, isLE_trans := TransCmp.isLE_trans }
  have : TransCmp (fun a b : Ref ι ρ π × Nat => compare a.2 b.2) := { eq_swap := OrientedCmp.eq_swap, isLE_trans := TransCmp.isLE_trans }
  have : (ord cmp cmpR : Ref ι ρ π × Nat → Ref ι ρ π × Nat → Ordering) = compareLex (fun a b => byPlace cmp cmpR a.1 b.1) fun a b => compare a.2 b.2 :=
    funext fun a => funext fun b => ord_is a b
  rw [this]
  infer_instance

/-- What the code sorts -/
def sorted (cmp : ι → ι → Ordering) (cmpR : ρ → ρ → Ordering) (keep : ι → Bool) (refs : List (Ref ι ρ π)) : List (Ref ι ρ π × Nat) :=
  (refs.zipIdx.filter fun r => keep r.1.ident).mergeSort fun a b => (ord cmp cmpR a b).isLE

omit [TransCmp cmp] [LawfulEqCmp cmp] [TransCmp cmpR] [LawfulEqCmp cmpR] in
theorem mem_sorted (keep : ι → Bool) (refs : List (Ref ι ρ π)) (r : Ref ι ρ π) (i : Nat) :
    (r, i) ∈ sorted cmp cmpR keep refs ↔ refs[i]? = some r ∧ keep r.ident := by
  simp [sorted, List.mem_zipIdx_iff_getElem?]

omit [LawfulEqCmp cmp] [LawfulEqCmp cmpR] in
theorem sorted_strictly (keep : ι → Bool) (refs : List (Ref ι ρ π)) :
    (sorted cmp cmpR keep refs).Pairwise fun a b => ord cmp cmpR a b = .lt := by
  have le := List.pairwise_mergeSort (le := fun a b : Ref ι ρ π × Nat => (ord cmp cmpR a b).isLE)
    (fun a b c => TransCmp.isLE_trans) (fun a b => by
      rw [Bool.or_eq_true]
      cases h : ord cmp cmpR a b
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (by rw [OrientedCmp.eq_swap (cmp := ord cmp cmpR), h]; rfl))
    (refs.zipIdx.filter fun r => keep r.1.ident)
  have two : (sorted cmp cmpR keep refs).Pairwise fun a b => a.2 ≠ b.2 := by
    refine List.Perm.pairwise (List.mergeSort_perm _ _).symm ?_ fun h => h.symm
    refine List.Pairwise.filter _ ?_
    have : (refs.zipIdx.map Prod.snd).Pairwise (· ≠ ·) := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact List.pairwise_map.1 this
  refine (le.and two).imp fun {a b} ⟨le, ne⟩ => ?_
  cases h : ord cmp cmpR a b
  · rfl
  · rw [ord_is, Ordering.then_eq_eq] at h
    exact absurd (LawfulEqCmp.eq_of_compare h.2) ne
  · rw [h] at le; cases le

/-- What the code goes through, one identifier after another -/
def once (cmp : ι → ι → Ordering) (cmpR : ρ → ρ → Ordering) (keep : ι → Bool) (refs : List (Ref ι ρ π)) : List (Ref ι ρ π) :=
  (dedup (same cmp cmpR) (sorted cmp cmpR keep refs)).map (·.1)

omit [TransCmp cmp] [TransCmp cmpR] in
theorem place_eq {a b : Ref ι ρ π} : byPlace cmp cmpR a b = .eq ↔ a.ident = b.ident ∧ a.range = b.range := by
  rw [byPlace, Ordering.then_eq_eq, LawfulEqCmp.compare_eq_iff_eq, LawfulEqCmp.compare_eq_iff_eq]

theorem mem_dedup_sorted (keep : ι → Bool) (refs : List (Ref ι ρ π)) (x : Ref ι ρ π × Nat) :
    x ∈ dedup (same cmp cmpR) (sorted cmp cmpR keep refs) ↔
      x ∈ sorted cmp cmpR keep refs ∧ ∀ y ∈ sorted cmp cmpR keep refs, same cmp cmpR y x → ¬ ord cmp cmpR y x = .lt := by
  refine mem_dedup (fun a b h h' => ?_) (fun a b c => TransCmp.lt_trans) (fun a b c h h' => ?_) (fun a b c h h' s => ?_) _ (sorted_strictly keep refs) x
  · rw [OrientedCmp.eq_swap (cmp := ord cmp cmpR), h] at h'; cases h'
  · rw [same_is, beq_iff_eq, place_eq] at h h' ⊢
    exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  · rw [same_is, beq_iff_eq] at s ⊢
    rw [ord_is] at h h'
    cases e : byPlace cmp cmpR a.1 b.1
    · exfalso
      have : (byPlace cmp cmpR b.1 c.1).isLE := by
        cases e' : byPlace cmp cmpR b.1 c.1 <;> simp_all
      have := TransCmp.lt_of_lt_of_isLE e this
      rw [s] at this; cases this
    · rfl
    · rw [e] at h; cases h

theorem once_strictly (keep : ι → Bool) (refs : List (Ref ι ρ π)) :
    (once cmp cmpR keep refs).Pairwise fun a b => byPlace cmp cmpR a b = .lt := by
  rw [once, List.pairwise_map]
  refine ((sorted_strictly keep refs).sublist (dedup_sublist _ _)).imp_of_mem fun {a b} ma mb lt => ?_
  rw [ord_is] at lt
  cases e : byPlace cmp cmpR a.1 b.1
  · rfl
  · have := ((mem_dedup_sorted keep refs b).1 mb).2 a ((mem_dedup_sorted keep refs a).1 ma).1 (by rw [same_is, e]; rfl)
    rw [ord_is] at this
    exact absurd lt this
  · rw [e] at lt; cases lt

theorem mem_once [BEq ι] [LawfulBEq ι] [BEq ρ] [LawfulBEq ρ] (keep : ι → Bool) (refs : List (Ref ι ρ π)) (r : Ref ι ρ π) :
    r ∈ once cmp cmpR keep refs ↔ keep r.ident ∧ refs.find? (fun a => key a == key r) = some r := by
  have keys : ∀ a : Ref ι ρ π, key a = key r ↔ a.ident = r.ident ∧ a.range = r.range := fun a => by simp [key]
  rw [once, List.mem_map, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨⟨a, i⟩, m, e⟩
    simp only at e
    subst e
    obtain ⟨m, no⟩ := (mem_dedup_sorted keep refs (a, i)).1 m
    obtain ⟨at_i, k⟩ := (mem_sorted keep refs a i).1 m
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 at_i
    refine ⟨k, by simp, i, lt, e, fun j hj => ?_⟩
    have hj' : j < refs.length := Nat.lt_trans hj lt
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq, keys]
    rintro ⟨e₁, e₂⟩
    have mj : (refs[j], j) ∈ sorted cmp cmpR keep refs := (mem_sorted keep refs _ j).2 ⟨List.getElem?_eq_getElem hj', by rw [e₁]; exact k⟩
    have pe : byPlace cmp cmpR refs[j] a = .eq := place_eq.2 ⟨e₁, e₂⟩
    refine no _ mj (by rw [same_is, pe]; rfl) ?_
    rw [ord_is, pe]
    exact Nat.compare_eq_lt.2 hj
  · rintro ⟨k, _, i, lt, e, no⟩
    refine ⟨(r, i), (mem_dedup_sorted keep refs (r, i)).2 ⟨(mem_sorted keep refs r i).2 ⟨by rw [← e]; exact List.getElem?_eq_getElem lt, k⟩, ?_⟩, rfl⟩
    rintro ⟨a, j⟩ m s o
    obtain ⟨at_j, _⟩ := (mem_sorted keep refs a j).1 m
    obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.1 at_j
    rw [same_is, beq_iff_eq] at s
    rw [ord_is, s] at o
    have := no j (Nat.compare_eq_lt.1 o)
    rw [ej] at this
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq, keys] at this
    exact this (place_eq.1 s)

/-! ## Both the same -/

theorem ours_is_lean [BEq ι] [LawfulBEq ι] [Hashable ι] [BEq ρ] [LawfulBEq ρ] [Hashable ρ] (sort : List (Ref ι ρ π) → List (Ref ι ρ π))
    (sorts : ∀ l, (sort l).Perm l ∧ (sort l).Pairwise fun a b => cmpR b.range a.range ≠ .lt) (keep : ι → Bool) (refs : List (Ref ι ρ π)) :
    ours cmp cmpR keep refs = (lean cmp sort keep refs).toList := by
  -- what Lean goes through
  generalize hL : (sort ((refsByIdAndRange refs).toList.map (·.2))).filter (fun r => keep r.ident) = L
  have mem : ∀ r, r ∈ L ↔ keep r.ident ∧ refs.find? (fun a => key a == key r) = some r := fun r => by
    rw [← hL, List.mem_filter, (sorts _).1.mem_iff, mem_values, and_comm]
  have apart : L.Pairwise fun a b => key a ≠ key b := by
    rw [← hL]
    exact ((sorts _).1.symm.pairwise (values_apart refs) fun h => h.symm).filter _
  have le : L.Pairwise fun a b => cmpR b.range a.range ≠ .lt := by
    rw [← hL]
    exact (sorts _).2.filter _
  have each : ∀ x, its cmp x (once cmp cmpR keep refs) = its cmp x L := by
    intro x
    refine eq_of_strict (R := fun a b => cmpR a.range b.range = .lt)
      (fun a b h h' => by rw [OrientedCmp.eq_swap (cmp := cmpR), h] at h'; cases h') ?_ ?_ fun r => ?_
    · refine ((once_strictly keep refs).filter _).imp_of_mem fun {a b} ma mb lt => ?_
      have ea := LawfulEqCmp.eq_of_compare (cmp := cmp) (eq_of_beq (List.mem_filter.1 ma).2)
      have eb := LawfulEqCmp.eq_of_compare (cmp := cmp) (eq_of_beq (List.mem_filter.1 mb).2)
      rwa [byPlace, ea, eb, ReflCmp.compare_self (cmp := cmp), Ordering.eq_then] at lt
    · refine ((apart.and le).filter _).imp_of_mem fun {a b} ma mb ⟨ne, le⟩ => ?_
      have ea := LawfulEqCmp.eq_of_compare (cmp := cmp) (eq_of_beq (List.mem_filter.1 ma).2)
      have eb := LawfulEqCmp.eq_of_compare (cmp := cmp) (eq_of_beq (List.mem_filter.1 mb).2)
      cases c : cmpR a.range b.range
      · rfl
      · exact absurd (by rw [key, key, ea, eb, LawfulEqCmp.eq_of_compare c]) ne
      · rw [OrientedCmp.eq_swap (cmp := cmpR), c] at le; exact absurd rfl le
    · rw [its, its, List.mem_filter, List.mem_filter, mem_once, mem]
  have up : (once cmp cmpR keep refs).Pairwise fun a b => (cmp a.ident b.ident).isLE := by
    refine (once_strictly keep refs).imp fun {a b} lt => ?_
    rw [byPlace] at lt
    cases c : cmp a.ident b.ident <;> simp_all
  have ⟨its_groups, in_order⟩ := groups_are (cmp := cmp) (once cmp cmpR keep refs) up
  have : ours cmp cmpR keep refs = groups cmp (once cmp cmpR keep refs) := rfl
  rw [this]
  refine eq_of_strict (R := fun a b => cmp a.1 b.1 = .lt) (fun a b h h' => by rw [OrientedCmp.eq_swap (cmp := cmp), h] at h'; cases h')
    in_order TreeMap.ordered_keys_toList fun ⟨x, i⟩ => ?_
  rw [its_groups, TreeMap.mem_toList_iff_getElem?_eq_some, lean, hL, has_all, each]

/-! ## Where the declarations are -/

section Decls

variable {ν δ : Type} {cmpN : ν → ν → Ordering} [TransCmp cmpN] [LawfulEqCmp cmpN]

/-- `toLspRefInfo`: for each reference, one after another, the declaration that it's in (its text, and where that is, if the environment says so)
goes into the table. -/
def decls (l : List (Option (ν × Option δ))) : TreeMap ν δ cmpN :=
  l.foldl (fun m p => match p with | some (n, some d) => m.insert n d | _ => m) ∅

/-- `into_lsp`: a declaration has a number, `parents` says what stands for it, and it's put in only if another one of the same text was since. -/
def declsOnce [BEq ν] (parents : Nat → ν × Option δ) (l : List (Option Nat)) : TreeMap ν δ cmpN × (ν → Option Nat) :=
  l.foldl (fun (m, said) p => match p with
    | some k => match parents k with
      | (n, some d) => if said n == some k then (m, said) else (m.insert n d, fun x => if x == n then some k else said x)
      | (_, none) => (m, said)
    | none => (m, said)) (∅, fun _ => none)

theorem decls_once [BEq ν] [LawfulBEq ν] (parents : Nat → ν × Option δ) (l : List (Option Nat)) :
    (declsOnce (cmpN := cmpN) parents l).1.toList = (decls (cmpN := cmpN) (l.map (·.map parents))).toList := by
  suffices h : ∀ (m m' : TreeMap ν δ cmpN) (said : ν → Option Nat), (∀ x : ν, m[x]? = m'[x]?) → (∀ (n : ν) k, said n = some k → ∃ d, parents k = (n, some d) ∧ m[n]? = some d) →
      ∀ x : ν, ((l.foldl (fun (m, said) p => match p with
        | some k => match parents k with
          | (n, some d) => if said n == some k then (m, said) else (m.insert n d, fun x => if x == n then some k else said x)
          | (_, none) => (m, said)
        | none => (m, said)) (m, said)).1)[x]? =
        ((l.map (·.map parents)).foldl (fun m p => match p with | some (n, some d) => m.insert n d | _ => m) m')[x]? by
    have := h ∅ ∅ (fun _ => none) (fun _ => rfl) (fun n k (h : none = some k) => by cases h)
    refine eq_of_strict (R := fun a b => cmpN a.1 b.1 = .lt) (fun a b h h' => by rw [OrientedCmp.eq_swap (cmp := cmpN), h] at h'; cases h')
      TreeMap.ordered_keys_toList TreeMap.ordered_keys_toList fun ⟨x, i⟩ => ?_
    rw [TreeMap.mem_toList_iff_getElem?_eq_some, TreeMap.mem_toList_iff_getElem?_eq_some, declsOnce, decls, this]
  induction l with
  | nil => exact fun m m' said h _ => h
  | cons p l ih =>
    intro m m' said same is_said
    simp only [List.map_cons, List.foldl_cons]
    rcases p with _ | k
    · exact ih m m' said same is_said
    rcases e : parents k with ⟨n, _ | d⟩
    · simp only [Option.map_some, e]
      exact ih m m' said same is_said
    · simp only [Option.map_some, e]
      by_cases s : said n = some k
      · -- it's there already
        simp only [s, beq_self_eq_true, ite_true]
        refine ih m (m'.insert n d) said (fun x => ?_) is_said
        obtain ⟨d', e', at_n⟩ := is_said n k s
        rw [e] at e'
        cases e'
        rw [TreeMap.getElem?_insert]
        split
        · rename_i h
          rw [← LawfulEqCmp.eq_of_compare h, at_n]
        · exact same x
      · have : (said n == some k) = false := by simpa using s
        simp only [this, Bool.false_eq_true, ite_false]
        refine ih (m.insert n d) (m'.insert n d) _ (fun x => ?_) fun x j h => ?_
        · rw [TreeMap.getElem?_insert, TreeMap.getElem?_insert, same]
        · by_cases en : x = n
          · subst en
            simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
            subst h
            exact ⟨d, e, by simp⟩
          · have : (x == n) = false := by simpa using en
            simp only [this, Bool.false_eq_true, ite_false] at h
            obtain ⟨d', e', at_x⟩ := is_said x j h
            refine ⟨d', e', ?_⟩
            rw [TreeMap.getElem?_insert]
            split
            · rename_i h
              exact absurd (LawfulEqCmp.eq_of_compare h).symm en
            · exact at_x

end Decls

end ReferencesOnce

#print axioms ReferencesOnce.ours_is_lean
#print axioms ReferencesOnce.decls_once

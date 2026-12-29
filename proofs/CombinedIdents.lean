import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Which identifiers become one (`server/references/classes.rs`, spec 043 FR12)

`combineIdents` (Lean/Server/References.lean) is told of pairs of identifiers that mean the same: a variable's definition and what's defined at the
same place, a variable and the one that it stands for. It keeps a hash map from each to another one, follows its chains to their ends, gathers what
ends at the same place in a hash set, and makes all of a set one identifier: the end of its chains, or if that's no constant, the first constant in
the set's order.

The code has classes of numbered identifiers instead, joins two of them at each pair, and makes Lean's map and set only for a class with several
constants, where their order decides, and all of these in one pass (`sets_are`). This file has both, `lean` word for word from Lean's source and `ours` as the code has it, and proves that for
every list of pairs and every identifier they say the same, and that Lean's loops end (`ours_is_lean`).

## What's taken as given

Lean's `Std.HashMap` and `Std.HashSet` are what Lean's library proves of them, and their order is one function of what was put into them, in which
order: `toList` here, `hash_map::raw`'s `fold` in the code, which has Lean's buckets. An identifier's number stands for the identifier, since two
have one number exactly if they are equal (`Classes::number`). Two identifiers are equal exactly if they're of one kind and the bytes of their two
texts are (`BEq` derived, and `key`).

| here | in the code | as read |
|---|---|---|
| identifiers by their numbers | `ports/slean-lean/src/server/server/references/classes.rs` `Classes::number` | `292dddbc` |
| the same | `ports/slean-lean/src/server/server/references/classes.rs` `key` | `516af492` |
| `Classes.join` | `ports/slean-lean/src/server/server/references/classes.rs` `Classes::join` | `a727d807` |
| `Classes.best`, and `Classes.asks` | `ports/slean-lean/src/server/server/references/classes.rs` `Classes::becomes` | `1da5f340` |
| `Classes.sets` | `ports/slean-lean/src/server/server/references/classes.rs` `Classes::put_into` | `af7a1361` |
| `l`: the pairs, in Lean's order: what's at one place first, then what the info trees say | `ports/slean-lean/src/server/server/references/found.rs` `Found::into_lsp` | `5fb272b4` |
| the same: those that the info trees say | `ports/slean-lean/src/server/server/references/found.rs` `Walk::node` | `aa3ceb6a` |
| what's done with what `ours` says | `ports/slean-lean/src/server/server/references/classes.rs` `Classes::in_leans_order` | `eba72d09` |
-/

open Std

namespace CombinedIdents

variable {α : Type} [DecidableEq α] [Hashable α]

/-! ## As Lean has it -/

/-- `findCanonicalRepresentative`: `none` where its loop would never end. -/
def canon (m : HashMap α α) (x : α) : Option α :=
  match m[x]? with
  | none => some x
  | some y => canon m y
partial_fixpoint

/-- `insertIdMap` -/
def insertIdMap (m : HashMap α α) (id base : α) : Option (HashMap α α) := do
  let id ← canon m id
  let base ← canon m base
  return if base != id then m.insert id base else m

/-- `buildIdMap`: `l` are the calls of `insertIdMap`, in their order. -/
def buildIdMap (l : List (α × α)) : Option (HashMap α α) := l.foldlM (fun m p => insertIdMap m p.1 p.2) ∅

/-- `insertIntoClass` -/
def insertIntoClass (m : HashMap α α) (classes : HashMap α (HashSet α)) (id : α) : Option (HashMap α (HashSet α)) := do
  let representative ← canon m id
  let cls := classes.getD representative ∅
  return (classes.erase representative).insert representative (cls.insert id)

/-- The `match` that finds the best representative. -/
def better (isConst : α → Bool) (best id : α) : α := if isConst best then best else if isConst id then id else best

/-- `useConstRepresentatives` -/
def useConstRepresentatives (isConst : α → Bool) (m : HashMap α α) : Option (HashMap α α) := do
  let classes ← m.toList.foldlM (fun classes p => do insertIntoClass m (← insertIntoClass m classes p.1) p.2) ∅
  return classes.toList.foldl (fun r c =>
    let best := c.2.toList.foldl (better isConst) c.1
    c.2.toList.foldl (fun r id => if id != best then r.insert id best else r) r) ∅

/-- What a reference to `id` becomes: one to another identifier, with `id` as its alias, or what it is. -/
def lean (isConst : α → Bool) (l : List (α × α)) (id : α) : Option (Option α) := do
  let r ← useConstRepresentatives isConst (← buildIdMap l)
  if r.contains id then some <$> canon r id else return none

/-! ## As the code has it -/

def set {β : Type} (f : α → β) (x : α) (y : β) : α → β := fun z => if z == x then y else f z

structure Classes (α : Type) where
  /-- Which class each identifier is in. -/
  of : α → α
  members : α → List α
  representative : α → α
  /-- What Lean puts into its map, in this order. -/
  entries : List (α × α)

/-- Each identifier by itself. -/
def Classes.new : Classes α := ⟨id, fun c => [c], id, []⟩

/-- `Classes::join` -/
def Classes.join (s : Classes α) (a b : α) : Classes α :=
  let a := s.of a
  let b := s.of b
  if a == b then s else
    let small := if (s.members a).length < (s.members b).length then a else b
    let large := if (s.members a).length < (s.members b).length then b else a
    { of := (s.members small).foldl (fun of x => set of x large) s.of
      members := set (set s.members large (s.members large ++ s.members small)) small []
      representative := set s.representative large (s.representative b)
      entries := s.entries ++ [(s.representative a, s.representative b)] }

/-- The identifiers of `l`, two by two. -/
def flat (l : List (α × α)) : List α := l.flatMap fun p => [p.1, p.2]

/-- `Classes::put_into`: Lean's hash sets of the classes that are asked for, all of them in one pass over Lean's map. -/
def Classes.sets (s : Classes α) (asks : α → Bool) : α → HashSet α :=
  let m : HashMap α α := s.entries.foldl (fun m p => m.insert p.1 p.2) ∅
  (flat m.toList).foldl (fun sets x => if asks (s.of x) then set sets (s.of x) ((sets (s.of x)).insert x) else sets) fun _ => ∅

/-- For which classes `Classes::becomes` asks: those with several constants whose chains end at none. -/
def Classes.asks (s : Classes α) (isConst : α → Bool) (k : α) : Bool :=
  !isConst (s.representative k) && decide (1 < ((s.members k).filter isConst).length)

/-- `Classes::becomes` -/
def Classes.best (s : Classes α) (isConst : α → Bool) (x : α) : α :=
  let c := s.representative (s.of x)
  if isConst c then c else
    match (s.members (s.of x)).filter isConst with
    | [] => c
    | [k] => k
    | _ => ((s.sets (s.asks isConst) (s.of x)).toList.find? isConst).getD c

def ours (isConst : α → Bool) (l : List (α × α)) (id : α) : Option α :=
  let s : Classes α := l.foldl (fun s p => s.join p.1 p.2) .new
  let best := s.best isConst id
  if best == id then none else some best

/-! ## A chain, and its end -/

inductive Chain (m : HashMap α α) : α → α → Prop
  | stop {x : α} : m[x]? = none → Chain m x x
  | step {x y r : α} : m[x]? = some y → Chain m y r → Chain m x r

theorem Chain.canon {m : HashMap α α} {x r : α} (h : Chain m x r) : canon m x = some r := by
  induction h with
  | stop h => rw [CombinedIdents.canon]; simp [h]
  | step h _ ih => rw [CombinedIdents.canon]; simp [h, ih]

theorem Chain.last {m : HashMap α α} {x r : α} (h : Chain m x r) : m[r]? = none := by
  induction h with
  | stop h => exact h
  | step _ _ ih => exact ih

theorem Chain.insert {m : HashMap α α} {x r a b : α} (h : Chain m x r) (ha : m[a]? = none) (hb : m[b]? = none) (ne : a ≠ b) :
    Chain (m.insert a b) x (if r = a then b else r) := by
  have atb : (m.insert a b)[b]? = none := by simp [HashMap.getElem?_insert, ne, hb]
  induction h with
  | @stop x h =>
    by_cases e : x = a
    · subst e
      simp only [ite_true]
      exact .step (by simp) (.stop atb)
    · simp only [e, ite_false]
      exact .stop (by rw [HashMap.getElem?_insert]; simp [Ne.symm e, h])
  | @step x y r h _ ih =>
    have e : a ≠ x := fun e => by rw [e, h] at ha; cases ha
    exact .step (by rw [HashMap.getElem?_insert]; simp [e, h]) ih

/-! ## The classes are Lean's -/

/-- `f` says where each chain ends. -/
structure Sound (s : Classes α) (m : HashMap α α) (f : α → α) : Prop where
  representative : ∀ x, s.representative (s.of x) = f x
  members : ∀ c x, x ∈ s.members c ↔ s.of x = c
  own : ∀ x, s.of (f x) = s.of x
  chain : ∀ x, Chain m x (f x)
  entries : m = s.entries.foldl (fun m p => m.insert p.1 p.2) ∅

theorem sound_new : Sound (Classes.new : Classes α) ∅ id where
  representative := fun _ => rfl
  members := fun c x => by simp [Classes.new]
  own := fun _ => rfl
  chain := fun _ => .stop (by simp)
  entries := rfl

omit [Hashable α] in
theorem set_all {l : List α} {of : α → α} {c x : α} : l.foldl (fun of x => set of x c) of x = if x ∈ l then c else of x := by
  induction l generalizing of with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih]
    by_cases h : x ∈ l
    · simp [h]
    · by_cases e : x = y <;> simp [h, set, e]

theorem Sound.join {s : Classes α} {m : HashMap α α} {f : α → α} (h : Sound s m f) (a b : α) :
    ∃ m' f', insertIdMap m a b = some m' ∧ Sound (s.join a b) m' f' := by
  have same : f a = f b ↔ s.of a = s.of b :=
    ⟨fun e => by rw [← h.own a, ← h.own b, e], fun e => by rw [← h.representative a, ← h.representative b, e]⟩
  have ins : insertIdMap m a b = some (if f b != f a then m.insert (f a) (f b) else m) := by
    simp [insertIdMap, (h.chain a).canon, (h.chain b).canon]
  rw [ins]
  by_cases e : s.of a = s.of b
  · refine ⟨_, f, rfl, ?_⟩
    have : f b = f a := (same.2 e).symm
    simp only [this, bne_self_eq_false, Bool.false_eq_true, ite_false, Classes.join, e, beq_self_eq_true, ite_true]
    exact h
  have ne : f a ≠ f b := fun x => e (same.1 x)
  refine ⟨_, fun x => if f x = f a then f b else f x, rfl, ?_⟩
  have ne' : (f b != f a) = true := by simp [Ne.symm ne]
  simp only [ne', ite_true, Classes.join, beq_eq_false_iff_ne.2 e, Bool.false_eq_true, ite_false]
  generalize hs : (if (s.members (s.of a)).length < (s.members (s.of b)).length then s.of a else s.of b) = small
  generalize hl : (if (s.members (s.of a)).length < (s.members (s.of b)).length then s.of b else s.of a) = large
  have two : small ≠ large ∧ ∀ c, c = small ∨ c = large ↔ c = s.of a ∨ c = s.of b := by
    subst hs hl
    split
    · exact ⟨e, fun c => Iff.rfl⟩
    · exact ⟨fun x => e x.symm, fun c => Or.comm⟩
  obtain ⟨apart, two⟩ := two
  -- which class an identifier is in now
  have of : ∀ x, (s.members small).foldl (fun of x => set of x large) s.of x = if s.of x = small then large else s.of x := by
    intro x
    rw [set_all]
    simp only [h.members]
  have mine : ∀ x, f x = f a ↔ s.of x = s.of a :=
    fun x => ⟨fun e => by rw [← h.own x, ← h.own a, e], fun e => by rw [← h.representative x, ← h.representative a, e]⟩
  have its : ∀ x, f x = f b ↔ s.of x = s.of b :=
    fun x => ⟨fun e => by rw [← h.own x, ← h.own b, e], fun e => by rw [← h.representative x, ← h.representative b, e]⟩
  have in_it : ∀ x, (if s.of x = small then large else s.of x) = large ↔ s.of x = s.of a ∨ s.of x = s.of b := by
    intro x
    rw [← two]
    split <;> simp_all
  refine ⟨fun x => ?_, fun c x => ?_, fun x => ?_, fun x => ?_, ?_⟩ <;> try dsimp only
  · rw [of, h.representative]
    by_cases i : s.of x = s.of a ∨ s.of x = s.of b
    · rw [(in_it x).2 i]
      rcases i with i | i
      · simp [set, (mine x).2 i]
      · by_cases j : f x = f a <;> simp [set, j, (its x).2 i]
    · have no : ¬ (s.of x = small ∨ s.of x = large) := fun y => i ((two _).1 y)
      have : f x ≠ f a := fun y => i (.inl ((mine x).1 y))
      simp only [not_or] at no
      simp [set, no.1, no.2, this, h.representative]
  · rw [of]
    by_cases i : c = small
    · subst i
      simp only [set, beq_self_eq_true, ite_true, List.not_mem_nil, false_iff]
      split
      · exact fun e => apart e.symm
      · assumption
    · by_cases j : c = large
      · subst j
        simp only [set, beq_eq_false_iff_ne.2 i, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, List.mem_append, h.members]
        split <;> simp_all
      · simp only [set, beq_eq_false_iff_ne.2 i, beq_eq_false_iff_ne.2 j, Bool.false_eq_true, ite_false, h.members]
        split
        · rename_i k
          rw [k]
          exact ⟨fun x => absurd x.symm i, fun x => absurd x.symm j⟩
        · rfl
  · rw [of, of]
    by_cases i : s.of x = s.of a ∨ s.of x = s.of b
    · rw [(in_it x).2 i]
      have : (if f x = f a then f b else f x) = f b := by
        rcases i with i | i
        · simp [(mine x).2 i]
        · simp [(its x).2 i]
      rw [this]
      exact (in_it _).2 (.inr (h.own b))
    · have : f x ≠ f a := fun y => i (.inl ((mine x).1 y))
      simp only [this, ite_false, h.own]
  · exact (h.chain x).insert (h.chain a).last (h.chain b).last ne
  · rw [List.foldl_append, ← h.entries, h.representative, h.representative]
    rfl

theorem sound_all (l : List (α × α)) : ∀ {s : Classes α} {m : HashMap α α} {f : α → α}, Sound s m f →
    ∃ m' f', l.foldlM (fun m p => insertIdMap m p.1 p.2) m = some m' ∧ Sound (l.foldl (fun s p => s.join p.1 p.2) s) m' f' := by
  induction l with
  | nil => exact fun h => ⟨_, _, rfl, h⟩
  | cons p l ih =>
    intro s m f h
    obtain ⟨m', f', e, h'⟩ := h.join p.1 p.2
    obtain ⟨m'', f'', e', h''⟩ := ih h'
    exact ⟨m'', f'', by simp [List.foldlM_cons, e, e'], h''⟩

/-! ## Lean's classes are the same, in their order -/

omit [DecidableEq α] [Hashable α] in
theorem some_of_foldlM {β : Type} {f : β → α × α → Option β} {l : List (α × α)} {i : β} {g : β → α × α → β} (h : ∀ b p, f b p = some (g b p)) :
    l.foldlM f i = some (l.foldl g i) := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih => rw [List.foldlM_cons, h, List.foldl_cons]; exact ih

/-- `insertIntoClass`, where each chain's end is known. -/
def into (f : α → α) (classes : HashMap α (HashSet α)) (id : α) : HashMap α (HashSet α) :=
  (classes.erase (f id)).insert (f id) ((classes.getD (f id) ∅).insert id)

/-- Lean's set of the class of `c`, once `l` are in: what of `l` is in the class was put in, in this order. -/
theorem into_all (f : α → α) (c : α) : ∀ (l : List α) (classes : HashMap α (HashSet α)),
    (l.foldl (into f) classes)[c]? =
      if (l.filter fun x => f x == c) = [] then classes[c]?
      else some ((l.filter fun x => f x == c).foldl (fun s x => s.insert x) (classes.getD c ∅)) := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro classes
    rw [List.foldl_cons, ih]
    by_cases e : f x = c
    · subst e
      have own : (into f classes x)[f x]? = some ((classes.getD (f x) ∅).insert x) := by simp [into]
      have got : (into f classes x).getD (f x) ∅ = (classes.getD (f x) ∅).insert x := by
        rw [HashMap.getD_eq_getD_getElem?, own]; rfl
      simp only [List.filter_cons, beq_self_eq_true, ite_true, List.cons_ne_nil, ite_false, List.foldl_cons, own, got]
      split
      · rename_i none
        rw [none]
        rfl
      · rfl
    · have other : (into f classes x)[c]? = classes[c]? := by
        simp [into, HashMap.getElem?_insert, HashMap.getElem?_erase, e]
      have got : (into f classes x).getD c ∅ = classes.getD c ∅ := by
        rw [HashMap.getD_eq_getD_getElem?, other, ← HashMap.getD_eq_getD_getElem?]
      simp only [List.filter_cons, beq_eq_false_iff_ne.2 e, Bool.false_eq_true, ite_false, other, got]

/-- One pass makes each of the sets that are asked for as if it were the only one. -/
theorem sets_are (of : α → α) (asks : α → Bool) (k : α) (h : asks k = true) : ∀ (l : List α) (sets : α → HashSet α),
    l.foldl (fun sets x => if asks (of x) then set sets (of x) ((sets (of x)).insert x) else sets) sets k =
      (l.filter fun x => of x == k).foldl (fun s x => s.insert x) (sets k) := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro sets
    rw [List.foldl_cons, ih]
    by_cases e : of x = k
    · subst e
      simp [h, set]
    · have e' : (k == of x) = false := beq_eq_false_iff_ne.2 (Ne.symm e)
      have same : (if asks (of x) then set sets (of x) ((sets (of x)).insert x) else sets) k = sets k := by
        split
        · simp [set, e']
        · rfl
      rw [same]
      simp [e]

omit [DecidableEq α] [Hashable α] in
theorem foldl_flat {β : Type} (g : β → α → β) (l : List (α × α)) : ∀ i : β, l.foldl (fun b p => g (g b p.1) p.2) i = (flat l).foldl g i := by
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih => exact fun i => ih _

theorem mem_all {l : List α} {x : α} : ∀ {s : HashSet α}, x ∈ l.foldl (fun s x => s.insert x) s ↔ x ∈ l ∨ x ∈ s := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro s
    rw [List.foldl_cons, ih, HashSet.mem_insert]
    simp only [List.mem_cons, beq_iff_eq]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)

omit [DecidableEq α] [Hashable α] in
/-- The best of a class: what's the best so far if that's a constant, else the first constant of the others, else what it was. -/
theorem better_all (isConst : α → Bool) : ∀ (l : List α) (c : α),
    l.foldl (better isConst) c = if isConst c then c else (l.find? isConst).getD c := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons x l ih =>
    intro c
    rw [List.foldl_cons, ih, List.find?_cons]
    unfold better
    by_cases h : isConst c <;> by_cases k : isConst x <;> simp [h, k]

/-- One class of Lean's, put into its last map: each of its identifiers but the best one to that. -/
def put (isConst : α → Bool) (r : HashMap α α) (c : α × HashSet α) : HashMap α α :=
  let best := c.2.toList.foldl (better isConst) c.1
  c.2.toList.foldl (fun r id => if id != best then r.insert id best else r) r

theorem put_one {best x : α} : ∀ {l : List α} {r : HashMap α α},
    (l.foldl (fun r id => if id != best then r.insert id best else r) r)[x]? = if x ∈ l ∧ x ≠ best then some best else r[x]? := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro r
    rw [List.foldl_cons, ih]
    by_cases h : x = best
    · subst h
      by_cases k : y = x
      · simp [k]
      · simp [k, HashMap.getElem?_insert]
    · by_cases i : x ∈ l
      · simp [i, h]
      · by_cases k : y = x
        · subst k
          simp [i, h]
        · have k' : x ≠ y := fun e => k e.symm
          by_cases j : y = best <;> simp [i, h, j, k, k', HashMap.getElem?_insert]

/-- Lean's last map, of classes of which no two have an identifier in common. -/
theorem put_all (isConst : α → Bool) (f : α → α) (x : α) : ∀ (l : List (α × HashSet α)) (r : HashMap α α),
    (∀ c ∈ l, ∀ y ∈ c.2, f y = c.1) → l.Pairwise (fun a b => a.1 ≠ b.1) →
    (l.foldl (put isConst) r)[x]? =
      match l.find? (fun c => c.1 == f x) with
      | none => r[x]?
      | some c => if x ∈ c.2 ∧ x ≠ c.2.toList.foldl (better isConst) c.1 then some (c.2.toList.foldl (better isConst) c.1) else r[x]? := by
  intro l
  induction l with
  | nil => intro r _ _; rfl
  | cons c l ih =>
    intro r its apart
    obtain ⟨here, apart⟩ := List.pairwise_cons.1 apart
    rw [List.foldl_cons, ih _ (fun d hd => its d (List.mem_cons_of_mem _ hd)) apart, List.find?_cons]
    have one : (put isConst r c)[x]? = if x ∈ c.2 ∧ x ≠ c.2.toList.foldl (better isConst) c.1 then
        some (c.2.toList.foldl (better isConst) c.1) else r[x]? := by
      unfold put
      rw [put_one]
      simp only [HashSet.mem_toList]
    by_cases e : c.1 = f x
    · -- (no later one is of this class)
      have none : l.find? (fun c => c.1 == f x) = none := by
        rw [List.find?_eq_none]
        intro d hd
        simp only [beq_iff_eq]
        exact fun e' => here d hd (e.trans e'.symm)
      simp only [none, e, beq_self_eq_true]
      rw [one, e]
    · have other : (put isConst r c)[x]? = r[x]? := by
        rw [one]
        have : x ∉ c.2 := fun h => e (its c (List.mem_cons_self ..) x h).symm
        simp [this]
      simp only [beq_eq_false_iff_ne.2 e]
      cases l.find? (fun c => c.1 == f x) <;> simp only [other]

/-! ## What becomes of an identifier -/

/-- Lean's classes, by the entries of its first map. -/
def classes (m : HashMap α α) (f : α → α) : HashMap α (HashSet α) := (flat m.toList).foldl (into f) ∅

theorem classes_are {m : HashMap α α} {f : α → α} (chain : ∀ x, Chain m x (f x)) :
    m.toList.foldlM (fun classes p => do insertIntoClass m (← insertIntoClass m classes p.1) p.2) ∅ = some (classes m f) := by
  unfold classes
  rw [← foldl_flat]
  refine some_of_foldlM fun b p => ?_
  simp [insertIntoClass, (chain p.1).canon, (chain p.2).canon, into]

/-- What of the entries is in the class of `c`. -/
def its (m : HashMap α α) (f : α → α) (c : α) : List α := (flat m.toList).filter fun x => f x == c

theorem mem_its {m : HashMap α α} {f : α → α} {c x : α} : x ∈ its m f c ↔ x ∈ flat m.toList ∧ f x = c := by simp [its]

theorem class_is (m : HashMap α α) (f : α → α) (c : α) :
    (classes m f)[c]? = if its m f c = [] then none else some ((its m f c).foldl (fun s x => s.insert x) ∅) := by
  have := into_all f c (flat m.toList) ∅
  simp only [HashMap.getElem?_empty, HashMap.getD_empty] at this
  exact this

theorem mem_class {m : HashMap α α} {f : α → α} {c : α} {k : HashSet α} (h : (classes m f)[c]? = some k) (x : α) :
    x ∈ k ↔ x ∈ flat m.toList ∧ f x = c := by
  rw [class_is] at h
  split at h
  · cases h
  · rw [← Option.some.inj h, mem_all]
    simp [mem_its]

theorem mem_flat {m : HashMap α α} {x : α} : x ∈ flat m.toList ↔ m[x]? ≠ none ∨ ∃ y : α, m[y]? = some x := by
  simp only [flat, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.exists, HashMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · rintro ⟨a, b, h, rfl | rfl⟩
    · exact .inl (by simp [h])
    · exact .inr ⟨a, h⟩
  · rintro (h | ⟨y, h⟩)
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨x, z, hz, .inl rfl⟩
    · exact ⟨y, x, h, .inr rfl⟩

theorem Chain.end_is_named {m : HashMap α α} {x r : α} (h : Chain m x r) : x = r ∨ ∃ y : α, m[y]? = some r := by
  induction h with
  | stop _ => exact .inl rfl
  | @step x y r e _ ih => exact ih.elim (fun h => .inr ⟨x, h ▸ e⟩) .inr

/-- An identifier that no entry names is by itself. -/
theorem alone {m : HashMap α α} {f : α → α} (chain : ∀ x, Chain m x (f x)) {x : α} (h : x ∉ flat m.toList) :
    f x = x ∧ ∀ y, f y = x → y = x := by
  simp only [mem_flat, not_or, Classical.not_not, not_exists] at h
  constructor
  · have stays : Chain m x x := .stop h.1
    exact Option.some.inj ((chain x).canon.symm.trans stays.canon)
  · intro y e
    rcases (chain y).end_is_named with k | ⟨z, k⟩
    · exact k.trans e
    · rw [e] at k
      exact absurd k (h.2 z)

/-- What the best one of the class of `x` is in Lean. -/
def best (isConst : α → Bool) (m : HashMap α α) (f : α → α) (x : α) : α :=
  if isConst (f x) then f x else (((its m f (f x)).foldl (fun s x => s.insert x) (∅ : HashSet α)).toList.find? isConst).getD (f x)

theorem lean_is (isConst : α → Bool) {m : HashMap α α} {f : α → α} (chain : ∀ x, Chain m x (f x)) :
    ∃ r, useConstRepresentatives isConst m = some r ∧ (∀ y, r[y]? = if y = best isConst m f y then none else some (best isConst m f y)) := by
  refine ⟨_, by unfold useConstRepresentatives; rw [classes_are chain]; rfl, fun y => ?_⟩
  have own_class : ∀ c ∈ (classes m f).toList, ∀ z ∈ c.2, f z = c.1 := by
    intro c hc z hz
    exact ((mem_class (HashMap.mem_toList_iff_getElem?_eq_some.1 hc) z).1 hz).2
  have apart : (classes m f).toList.Pairwise (fun a b => a.1 ≠ b.1) :=
    HashMap.distinct_keys_toList.imp fun h e => by simp [e] at h
  have := put_all isConst f y (classes m f).toList ∅ own_class apart
  refine Eq.trans this ?_
  have found : (classes m f).toList.find? (fun c => c.1 == f y) = (classes m f)[f y]?.map (fun k => (f y, k)) := by
    cases h : (classes m f)[f y]? with
    | none =>
      simp only [Option.map_none, List.find?_eq_none]
      rintro ⟨a, k⟩ hc
      have := HashMap.mem_toList_iff_getElem?_eq_some.1 hc
      simp only [beq_iff_eq]
      rintro rfl
      rw [h] at this
      cases this
    | some k =>
      simp only [Option.map_some]
      cases g : (classes m f).toList.find? (fun c => c.1 == f y) with
      | none => exact absurd (HashMap.mem_toList_iff_getElem?_eq_some.2 h) fun i => by simpa using List.find?_eq_none.1 g _ i
      | some c =>
        obtain ⟨a, j⟩ := c
        have i := HashMap.mem_toList_iff_getElem?_eq_some.1 (List.mem_of_find?_eq_some g)
        have e : a = f y := by simpa using List.find?_some g
        subst e
        rw [h] at i
        rw [← Option.some.inj i]
  rw [found]
  by_cases named : y ∈ flat m.toList
  · have in_it : y ∈ its m f (f y) := mem_its.2 ⟨named, rfl⟩
    have any : its m f (f y) ≠ [] := fun e => by rw [e] at in_it; cases in_it
    have is : (classes m f)[f y]? = some ((its m f (f y)).foldl (fun s x => s.insert x) ∅) := by rw [class_is]; simp [any]
    rw [is]
    simp only [Option.map_some, better_all]
    have mem : y ∈ (its m f (f y)).foldl (fun s x => s.insert x) (∅ : HashSet α) := mem_all.2 (.inl in_it)
    simp only [mem, true_and, HashMap.getElem?_empty]
    by_cases e : y = best isConst m f y
    · have e' := e
      unfold best at e'
      simp [← e', ← e]
    · have e' := e
      unfold best at e'
      simp only [ne_eq, e', not_false_eq_true, ite_true, e, ite_false]
      rfl
  · obtain ⟨self, only⟩ := alone chain named
    have empty : its m f (f y) = [] := by
      rw [self, List.eq_nil_iff_forall_not_mem]
      intro z hz
      obtain ⟨hz, e⟩ := mem_its.1 hz
      exact named (only z e ▸ hz)
    have is : (classes m f)[f y]? = none := by rw [class_is]; simp [empty]
    have : best isConst m f y = y := by
      unfold best
      rw [empty, self]
      simp
    simp [is, this]

/-- What an identifier becomes in Lean, by the end of its chain and what's in its class. -/
theorem lean_as_best (isConst : α → Bool) {l : List (α × α)} {m : HashMap α α} {f : α → α} (built : buildIdMap l = some m)
    (chain : ∀ x, Chain m x (f x)) (own : ∀ x, f (f x) = f x) (x : α) :
    lean isConst l x = some (if best isConst m f x = x then none else some (best isConst m f x)) := by
  obtain ⟨r, e, is⟩ := lean_is isConst chain
  have at_x := is x
  -- (the best one of a class is its own)
  have same : ∀ y z, f y = f z → best isConst m f y = best isConst m f z := fun y z e => by unfold best; rw [e]
  have in_class : f (best isConst m f x) = f x := by
    unfold best
    split
    · exact own x
    · cases h : ((its m f (f x)).foldl (fun s x => s.insert x) (∅ : HashSet α)).toList.find? isConst with
      | none => exact own x
      | some k =>
        have : k ∈ (its m f (f x)).foldl (fun s x => s.insert x) (∅ : HashSet α) := HashSet.mem_toList.1 (List.mem_of_find?_eq_some h)
        rw [mem_all] at this
        exact this.elim (fun h => (mem_its.1 h).2) fun h => absurd h (by simp)
  have last : r[best isConst m f x]? = none := by
    rw [is, ite_eq_left (same _ _ in_class).symm]
  simp only [lean, built, Option.bind_eq_bind, Option.bind_some, e]
  by_cases h : x = best isConst m f x
  · rw [ite_eq_left h] at at_x
    have : r.contains x = false := by rw [HashMap.contains_eq_isSome_getElem?, at_x]; rfl
    simp [this, ← h]
  · rw [ite_eq_right h] at at_x
    have : r.contains x = true := by rw [HashMap.contains_eq_isSome_getElem?, at_x]; rfl
    have c : canon r x = some (best isConst m f x) := (Chain.step at_x (.stop last)).canon
    simp [this, c, Ne.symm h]

omit [DecidableEq α] [Hashable α] in
theorem find?_unique {p : α → Bool} {l : List α} {k : α} (h : ∀ x, x ∈ l ∧ p x ↔ x = k) : l.find? p = some k := by
  cases g : l.find? p with
  | none =>
    have := List.find?_eq_none.1 g k ((h k).2 rfl).1
    exact absurd ((h k).2 rfl).2 this
  | some x => rw [(h x).1 ⟨List.mem_of_find?_eq_some g, List.find?_some g⟩]

/-- **What the code makes of an identifier is what Lean makes of it,** and Lean's loops end. -/
theorem ours_is_lean (isConst : α → Bool) (l : List (α × α)) (x : α) : lean isConst l x = some (ours isConst l x) := by
  obtain ⟨m, f, built, h⟩ := sound_all l sound_new
  have own : ∀ y, f (f y) = f y := fun y => by rw [← h.representative (f y), h.own, h.representative]
  rw [lean_as_best isConst built h.chain own]
  unfold ours
  generalize l.foldl (fun s p => s.join p.1 p.2) Classes.new = s at h
  have same : s.best isConst x = best isConst m f x := by
    unfold Classes.best best
    simp only [h.representative]
    split
    · rfl
    rename_i no
    -- the constants of the class, by its members and by Lean's set of it
    have mem : ∀ y, y ∈ ((its m f (f x)).foldl (fun s x => s.insert x) (∅ : HashSet α)).toList ∧ isConst y ↔ y ∈ (s.members (s.of x)).filter isConst := by
      intro y
      rw [HashSet.mem_toList, mem_all, List.mem_filter, h.members, mem_its]
      simp only [HashSet.not_mem_empty, or_false]
      refine and_congr_left fun c => ?_
      constructor
      · rintro ⟨_, e⟩
        rw [← h.own y, ← h.own x, e]
      · intro e
        have e : f y = f x := by rw [← h.representative y, ← h.representative x, e]
        refine ⟨Classical.byContradiction fun named => ?_, e⟩
        have := (alone h.chain named).1
        rw [← e, this] at no
        exact no c
    split
    · rename_i no_const
      have : ((its m f (f x)).foldl (fun s x => s.insert x) (∅ : HashSet α)).toList.find? isConst = none := by
        rw [List.find?_eq_none]
        intro y hy c
        have := (mem y).1 ⟨hy, c⟩
        rw [no_const] at this
        cases this
      rw [this]
      rfl
    · rename_i k one
      rw [find?_unique (k := k) fun y => by rw [mem, one, List.mem_singleton]]
      rfl
    · rename_i some several
      have asks : s.asks isConst (s.of x) = true := by
        simp only [Classes.asks, h.representative, no, Bool.not_false, Bool.true_and, decide_eq_true_eq]
        match g : (s.members (s.of x)).filter isConst with
        | [] => exact absurd g some
        | [k] => exact absurd g (several k)
        | _ :: _ :: _ => simp
      have one_class : (fun y => s.of y == s.of x) = fun y => f y == f x := by
        funext y
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun e => by rw [← h.representative y, ← h.representative x, e], fun e => by rw [← h.own y, ← h.own x, e]⟩
      unfold Classes.sets
      rw [← h.entries, sets_are _ _ _ asks, one_class]
      rfl
  show _ = some (if s.best isConst x == x then none else some (s.best isConst x))
  rw [same]
  by_cases e : best isConst m f x = x <;> simp [e]

end CombinedIdents

#print axioms CombinedIdents.ours_is_lean

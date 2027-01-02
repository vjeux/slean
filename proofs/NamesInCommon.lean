/-!
# The names that several of an import's modules have (`engines/slean-olean-abi/src/names.rs`, `import.rs`, spec 012 FR17)

Lean makes the maps of an import by looking each constant up in what's there already, one after the other. slean puts each one in without looking at the
maps, and settles those that are there more than once at the end, in their order (`resolve`). Which these are it finds in one of two ways:

* a file that runs beside others shares its modules with them: the names of each module are entered once for a process (`Names::enter`), and an import asks
  which ones its own modules share (`Names::in_common`, `by_names`);
* any other import has nobody to share with: it puts its names into parts by the buckets of its maps, and goes through each part by itself, on whichever
  thread (`Parts::go_through`, `fill_part`, `by_parts`).

This file proves, for any imports that entered their modules before and in whichever order, that

1. an import is told each name that it has more than once, with all of its places in the order of the import, and no other (`in_common_right`);
2. the maps are the ones that Lean's inserts make, one after the other: the same constants in the same buckets, in the same order in each, the
   same number of them, and where two modules define a constant differently the same first one that ends the import (`maps_are_leans`);
3. the names that `const2ModIdx` gives to another module are those that a look at every name finds (`taken_right`);
4. an import that nobody told anything has these maps and these names, too, however many parts it goes by and whichever is done first
   (`an_import_alone`, `an_import_alone_modules`);
5. half a hash says in which bucket a name is (`of_short`), and the bits of it that say which part it's in say the same of its bucket in each map
   (`splits_by_bits`, `own_by_bits`, `buckets_of_part`).

What it takes as given: `HashTable`, `HashMap` and `Vec::sort_unstable` do what their documentation says; the names that lie in an array stay as
they are as long as somebody has a number of it (it's never freed: `build_maps` asks); and two names that are the same have the same hash. (Of a name that lies in a file's region, where nobody has read it yet, the hash is
worked out of the file's rows, by the function that makes the name there: `Known` of `proofs/PagesMadeWhenRead.lean`.)

A name is one of `N` here, and what the map leads to one of `V`: the key's own object is part of that, since Lean puts the new one in place of the
old one too. `subsumesInfo` is any function `S` of what the map has when it's asked (`constMap[n]?`) and of the two constants.

| here | in the code | as read |
|---|---|---|
| `Known.name` | `engines/slean-olean-abi/src/names.rs` `Known::add` | `d21b441e` |
| `Known.name`: which name is there | `engines/slean-olean-abi/src/names.rs` `is_it` | `a38528fc` |
| the same: two that are one | `engines/slean-olean-abi/src/names.rs` `is_same` | `ba678df5` |
| `Entered`: whose arrays are apart | `engines/slean-olean-abi/src/names.rs` `Names::enter` | `e312918e` |
| `inCommon` | `engines/slean-olean-abi/src/names.rs` `Names::in_common` | `77a5e859` |
| `those` | `engines/slean-olean-abi/src/names.rs` `Places::those` | `d2fae6da` |
| `where?` | `engines/slean-olean-abi/src/names.rs` `Places::of` | `c1733226` |
| `first` | `engines/slean-olean-abi/src/names.rs` `Names::first` | `5e874889` |
| `later` | `engines/slean-olean-abi/src/import.rs` `Entries::later` | `39bb41e9` |
| the hashes, source after source | `engines/slean-olean-abi/src/import.rs` `Entries::hashes` | `16786c47` |
| `fill` | `engines/slean-olean-abi/src/import.rs` `fill` | `a80e4641` |
| the same, and `Filled.step`: one cell in front of its list | `engines/slean-olean-abi/src/import.rs` `new_cell` | `8c62d328` |
| `resolve` | `engines/slean-olean-abi/src/import.rs` `resolve` | `b1459720` |
| `taken` | `engines/slean-olean-abi/src/import.rs` `taken` | `37c6fd41` |
| the same: in order | `engines/slean-olean-abi/src/import.rs` `told` | `28c54e40` |
| `Map.find` | `engines/slean-olean-abi/src/import.rs` `Map::cell` | `b7110c47` |
| which entries a map has | `engines/slean-olean-abi/src/import.rs` `build_maps` | `4ab738db` |
| the same: of a file that runs beside others | `engines/slean-olean-abi/src/import.rs` `by_names` | `cf9a066e` |
| the same: a module's constants | `engines/slean-olean-abi/src/import.rs` `constants` | `ffdfcc6d` |
| the same: what `const2ModIdx` has, a module's constants first | `engines/slean-olean-abi/src/import.rs` `with_ir` | `dda84276` |
| `Filled.step`: what had a name before | `engines/slean-olean-abi/src/names.rs` `Parts::go_through` | `3c9c53b0` |
| `Filled.step`: what goes in, and what's noted | `engines/slean-olean-abi/src/import.rs` `fill_part` | `92338c63` |
| `together`, and what's settled behind it | `engines/slean-olean-abi/src/import.rs` `by_parts` | `f4ffb532` |
| `part`, `partOf` | `engines/slean-olean-abi/src/names.rs` `Parts::of` | `55be7697` |
| `buckets_of_part` | `engines/slean-olean-abi/src/names.rs` `Parts::buckets` | `68160720` |
| `firstInPart` | `engines/slean-olean-abi/src/names.rs` `Parts::first` | `c0d2fedc` |
| `short`, `ofShort` | `engines/slean-base/src/buckets.rs` `Buckets::short` | `ba721122` |
| `ofShort` | `engines/slean-base/src/buckets.rs` `Buckets::of_short` | `49a6663d` |
-/

set_option linter.unusedSectionVars false

namespace NamesInCommon

def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a b) : upd f a b a = b := by simp [upd]
theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a x} (b) (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]

/-! ## Places, and lists of them in order -/

/-- A name's place: which array, and where in it. An import's are numbered in its own order. -/
abbrev Pos := Nat × Nat

def Pos.lt (p q : Pos) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

instance : DecidableRel Pos.lt := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem Pos.irrefl (p : Pos) : ¬ p.lt p := by unfold Pos.lt; omega
theorem Pos.trans {p q r : Pos} (h : p.lt q) (h' : q.lt r) : p.lt r := by unfold Pos.lt at *; omega
theorem Pos.total {p q : Pos} (h : p ≠ q) (h' : ¬ q.lt p) : p.lt q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold Pos.lt at *; simp only [ne_eq, Prod.mk.injEq] at *; omega

/-- In order, none twice. -/
abbrev Ordered (l : List Pos) : Prop := l.Pairwise Pos.lt

theorem Ordered.nodup {l} (h : Ordered l) : l.Nodup := by
  refine List.Pairwise.imp (S := (· ≠ ·)) (fun {a b} h e => ?_) h
  subst e; exact Pos.irrefl a h

/-- Two lists in order that have the same places are the same list. -/
theorem Ordered.eq {l₁ l₂ : List Pos} (h₁ : Ordered l₁) (h₂ : Ordered l₂) (h : ∀ p, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons b s => exact absurd ((h b).2 (.head _)) (by simp)
  | cons a t ih => cases l₂ with
    | nil => exact absurd ((h a).1 (.head _)) (by simp)
    | cons b s =>
      rw [Ordered, List.pairwise_cons] at h₁ h₂
      have e : a = b := by
        rcases List.mem_cons.1 ((h a).1 (.head _)) with e | ha
        · exact e
        · rcases List.mem_cons.1 ((h b).2 (.head _)) with e | hb
          · exact e.symm
          · exact absurd (Pos.trans (h₂.1 a ha) (h₁.1 b hb)) (Pos.irrefl _)
      subst e
      congr 1
      refine ih h₁.2 h₂.2 fun p => ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases List.mem_cons.1 ((h p).1 (.tail _ hp)) with e | hp'
        · exact absurd (h₁.1 p hp) (e ▸ Pos.irrefl _)
        · exact hp'
      · rcases List.mem_cons.1 ((h p).2 (.tail _ hp)) with e | hp'
        · exact absurd (h₂.1 p hp) (e ▸ Pos.irrefl _)
        · exact hp'

/-- `sort_unstable`: the same places, in order. -/
structure Sorts (sort : List Pos → List Pos) : Prop where
  perm : ∀ l, (sort l).Perm l
  le : ∀ l, (sort l).Pairwise fun p q => ¬ q.lt p

theorem Sorts.ordered {sort} (h : Sorts sort) {l} (hl : l.Nodup) : Ordered (sort l) := by
  have h₁ := h.le l
  have h₂ : (sort l).Pairwise (· ≠ ·) := (h.perm l).nodup_iff.2 hl
  exact (h₁.and h₂).imp fun h => Pos.total h.2 h.1

theorem Sorts.mem {sort} (h : Sorts sort) {l p} : p ∈ sort l ↔ p ∈ l := (h.perm l).mem_iff

/-! ## What is entered -/

variable {N O : Type} [DecidableEq N] [DecidableEq O]

/-- `Common`: where a name is that is at several places, and whether an import can have two of them. -/
structure Common where
  places : List Pos
  both : Bool

/-- `Is` -/
inductive Is where
  | there (p : Pos)
  | common (one : Nat)

/-- `Known`: `len` is `common`'s length. -/
structure Known (N : Type) where
  table : N → Option Is := fun _ => none
  common : Nat → Common := fun _ => ⟨[], false⟩
  len : Nat := 0
  byArray : Nat → List Nat := fun _ => []

/-- The number of what says a name's places, made where it was at one only. -/
def Known.one (k : Known N) (n : N) : Is → Known N × Nat
  | .common one => (k, one)
  | .there first =>
    ({ k with common := upd k.common k.len ⟨[first], false⟩, len := k.len + 1, table := upd k.table n (some (.common k.len)) }, k.len)

/-- Notes `one` for the array of each of these places. -/
def note (one : Nat) (places : List Pos) (b : Nat → List Nat) : Nat → List Nat :=
  places.foldl (fun b p => upd b p.1 (b p.1 ++ [one])) b

/-- What `Known::add` does with one name, `n` at `here`. (`of`: whose names each array has.) -/
def Known.name (of : Nat → O) (k : Known N) (here : Pos) (n : N) : Known N :=
  match k.table n with
  | none => { k with table := upd k.table n (some (.there here)) }
  | some is =>
    let (k, one) := k.one n is
    let c := k.common one
    let places := c.places ++ [here]
    if c.both then
      { k with common := upd k.common one ⟨places, true⟩, byArray := note one [here] k.byArray }
    else if c.places.head?.map (fun p => of p.1) ≠ some (of here.1) ∨ c.places.getLast?.map (·.1) = some here.1 then
      { k with common := upd k.common one ⟨places, true⟩, byArray := note one places k.byArray }
    else { k with common := upd k.common one ⟨places, false⟩ }

/-- Every name that was entered and its place, in the order in which they were. -/
abbrev Log (N : Type) := List (Pos × N)

/-- Where the name `n` is. -/
def Log.of (L : Log N) (n : N) : List Pos := (L.filter fun e => e.2 = n).map (·.1)

theorem Log.mem_of {L : Log N} {n p} : p ∈ L.of n ↔ (p, n) ∈ L := by
  simp [Log.of]

/-- What holds of `Known` whatever was entered. -/
structure Good (of : Nat → O) (L : Log N) (k : Known N) : Prop where
  none : ∀ n, k.table n = none → L.of n = []
  there : ∀ n p, k.table n = some (.there p) → L.of n = [p]
  common : ∀ n i, k.table n = some (.common i) → i < k.len ∧ (k.common i).places = L.of n
  one : ∀ n m i, k.table n = some (.common i) → k.table m = some (.common i) → n = m
  its : ∀ i, i < k.len → ∃ n, k.table n = some (.common i)
  /-- As long as no import can have two of a name's places, they are all in one module's arrays, one in each. -/
  apart : ∀ i, i < k.len → (k.common i).both = false →
    (∀ p q, p ∈ (k.common i).places → q ∈ (k.common i).places → of p.1 = of q.1) ∧ (k.common i).places.Pairwise fun p q => p.1 ≠ q.1
  told : ∀ i p, i < k.len → (k.common i).both = true → p ∈ (k.common i).places → i ∈ k.byArray p.1
  tells : ∀ i w, i ∈ k.byArray w → i < k.len

theorem Good.new (of : Nat → O) : Good of ([] : Log N) ({} : Known N) := by
  constructor <;> simp [Log.of]

theorem mem_note {one : Nat} {places : List Pos} {b : Nat → List Nat} {i w} :
    i ∈ note one places b w ↔ i ∈ b w ∨ i = one ∧ ∃ p, p ∈ places ∧ p.1 = w := by
  induction places generalizing b with
  | nil => simp [note]
  | cons a t ih =>
    rw [note, List.foldl_cons, ← note, ih]
    by_cases h : w = a.1
    · subst h
      rw [upd_same, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | h) | ⟨h, _⟩)
        · exact .inl h
        · exact .inr ⟨h, a, .head _, rfl⟩
        · exact .inr ⟨h, a, .head _, rfl⟩
      · rintro (h | ⟨h, _⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
    · rw [upd_ne _ _ h]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr ⟨h.1, .inr h.2⟩
      · rintro (h' | ⟨h1, h2 | h2⟩)
        · exact .inl h'
        · exact absurd h2.symm h
        · exact .inr ⟨h1, h2⟩

theorem Log.of_append (L : Log N) (p n m) : Log.of (L ++ [(p, n)]) m = if m = n then L.of m ++ [p] else L.of m := by
  by_cases h : m = n
  · subst h; simp [Log.of]
  · have h' : ¬ n = m := fun e => h e.symm
    simp [Log.of, h, h']

/-- The places of a name are in order, as all are. -/
theorem Log.ordered {L : Log N} (h : Ordered (L.map (·.1))) (n) : Ordered (L.of n) :=
  h.sublist ((List.filter_sublist).map _)

theorem getLast_max {l : List Pos} (h : Ordered l) {p q} (hp : p ∈ l) (hq : l.getLast? = some q) : p = q ∨ p.lt q := by
  obtain ⟨t, rfl⟩ : ∃ t, l = t ++ [q] := by
    rw [List.getLast?_eq_some_iff] at hq; exact hq
  rcases List.mem_append.1 hp with h1 | h1
  · exact .inr ((List.pairwise_append.1 h).2.2 p h1 q (by simp))
  · exact .inl (by simpa using h1)

/-- The number that a name with a place has is one of a list that is as it should be: with the name's places so far. -/
theorem Good.withOne {of : Nat → O} {L : Log N} {k : Known N} (h : Good of L k) {n is} (hn : k.table n = some is) :
    Good of L (k.one n is).1 ∧ (k.one n is).1.table n = some (.common (k.one n is).2) := by
  cases is with
  | common one => exact ⟨h, hn⟩
  | there first =>
    have old : ∀ {i}, i < k.len → upd k.common k.len ⟨[first], false⟩ i = k.common i := fun hi =>
      upd_ne _ _ (Nat.ne_of_lt hi)
    have not_n : ∀ {m i}, m ≠ n → (upd k.table n (some (.common k.len)) m = some (.common i) ↔ k.table m = some (.common i)) :=
      fun hm => by rw [upd_ne _ _ hm]
    refine ⟨⟨fun m hm => ?_, fun m p hm => ?_, fun m i hm => ?_, fun m m' i hm hm' => ?_, fun i hi => ?_, fun i hi hb => ?_,
      fun i p hi hb hp => ?_, fun i w hi => ?_⟩, by simp [Known.one]⟩
    · by_cases e : m = n
      · subst e; simp [Known.one] at hm
      · exact h.none m (by simpa [Known.one, upd_ne _ _ e] using hm)
    · by_cases e : m = n
      · subst e; simp [Known.one] at hm
      · exact h.there m p (by simpa [Known.one, upd_ne _ _ e] using hm)
    · by_cases e : m = n
      · subst e
        have hi : k.len = i := by simpa [Known.one] using hm
        subst hi
        exact ⟨Nat.lt_succ_self _, by simp [Known.one, h.there m first hn]⟩
      · have hm' := (not_n e).1 hm
        have := h.common m i hm'
        exact ⟨Nat.lt_succ_of_lt this.1, by simpa [Known.one, old this.1] using this.2⟩
    · by_cases e : m = n <;> by_cases e' : m' = n
      · rw [e, e']
      · subst e
        have hi : k.len = i := by simpa [Known.one] using hm
        have := (h.common m' i ((not_n e').1 hm')).1
        omega
      · subst e'
        have hi : k.len = i := by simpa [Known.one] using hm'
        have := (h.common m i ((not_n e).1 hm)).1
        omega
      · exact h.one m m' i ((not_n e).1 hm) ((not_n e').1 hm')
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · obtain ⟨m, hm⟩ := h.its i hi
        by_cases e : m = n
        · subst e; rw [hn] at hm; cases hm
        · exact ⟨m, (not_n e).2 hm⟩
      · exact ⟨n, by simp [Known.one, hi]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · simpa [Known.one, old hi] using h.apart i hi (by simpa [Known.one, old hi] using hb)
      · subst hi; simp [Known.one]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact h.told i p hi (by simpa [Known.one, old hi] using hb) (by simpa [Known.one, old hi] using hp)
      · subst hi; simp [Known.one] at hb
    · exact Nat.lt_succ_of_lt (h.tells i w hi)

theorem Good.name {of : Nat → O} {L : Log N} {k : Known N} (h : Good of L k) (here : Pos) (n : N)
    (ho : Ordered ((L ++ [(here, n)]).map (·.1))) : Good of (L ++ [(here, n)]) (k.name of here n) := by
  have hL : Ordered (L.map (·.1)) := by
    rw [List.map_append] at ho; exact (List.pairwise_append.1 ho).1
  have behind : ∀ p, p ∈ L.of n → p.lt here := fun p hp => by
    rw [List.map_append] at ho
    exact (List.pairwise_append.1 ho).2.2 p (List.mem_map_of_mem (f := (·.1)) (Log.mem_of.1 hp)) here (by simp)
  cases hn : k.table n with
  | none =>
    have hk : k.name of here n = { k with table := upd k.table n (some (.there here)) } := by simp [Known.name, hn]
    rw [hk]
    have not_n : ∀ {m i}, upd k.table n (some (.there here)) m = some (.common i) ↔ k.table m = some (.common i) := fun {m i} => by
      by_cases e : m = n
      · subst e; simp [hn]
      · rw [upd_ne _ _ e]
    refine ⟨fun m hm => ?_, fun m p hm => ?_, fun m i hm => ?_, fun m m' i hm hm' => h.one m m' i (not_n.1 hm) (not_n.1 hm'),
      fun i hi => (h.its i hi).imp fun m hm => not_n.2 hm, h.apart, h.told, h.tells⟩
    · rw [Log.of_append]
      by_cases e : m = n
      · subst e; simp at hm
      · rw [ite_eq_right e]; exact h.none m (by simpa [upd_ne _ _ e] using hm)
    · rw [Log.of_append]
      by_cases e : m = n
      · subst e
        have : here = p := by simpa using hm
        rw [ite_eq_left rfl, h.none m hn, this]; rfl
      · rw [ite_eq_right e]; exact h.there m p (by simpa [upd_ne _ _ e] using hm)
    · have hm' := not_n.1 hm
      have e : m ≠ n := fun e => by rw [e, hn] at hm'; cases hm'
      rw [Log.of_append, ite_eq_right e]; exact h.common m i hm'
  | some is =>
    obtain ⟨g, hg⟩ := h.withOne hn
    generalize hk1 : (k.one n is).1 = k1 at g hg
    generalize h1 : (k.one n is).2 = one at hg
    obtain ⟨hlt, hp⟩ := g.common n one hg
    -- what is so whatever becomes of `both` and `byArray`
    have key : ∀ (both : Bool) (b : Nat → List Nat),
        (both = false → (∀ p q, p ∈ L.of n ++ [here] → q ∈ L.of n ++ [here] → of p.1 = of q.1) ∧
          (L.of n ++ [here]).Pairwise fun p q => p.1 ≠ q.1) →
        (∀ i p, i < k1.len → i ≠ one → (k1.common i).both = true → p ∈ (k1.common i).places → i ∈ b p.1) →
        (both = true → ∀ p, p ∈ L.of n ++ [here] → one ∈ b p.1) → (∀ i w, i ∈ b w → i < k1.len) →
        Good of (L ++ [(here, n)]) { k1 with common := upd k1.common one ⟨(k1.common one).places ++ [here], both⟩, byArray := b } := by
      intro both b h2 h3 h4 h5
      have other : ∀ {m i}, m ≠ n → k1.table m = some (.common i) → i ≠ one := fun hm h6 e =>
        hm (g.one _ _ _ h6 (e ▸ hg))
      refine ⟨fun m hm => ?_, fun m p hm => ?_, fun m i hm => ?_, g.one, g.its, fun i hi hb => ?_, fun i p hi hb hp' => ?_, h5⟩
      · have e : m ≠ n := fun e => by rw [e] at hm; exact absurd (hg.symm.trans hm) (by simp)
        rw [Log.of_append, ite_eq_right e]; exact g.none m hm
      · have e : m ≠ n := fun e => by rw [e] at hm; exact absurd (hg.symm.trans hm) (by simp)
        rw [Log.of_append, ite_eq_right e]; exact g.there m p hm
      · by_cases e : m = n
        · subst e
          have : one = i := by have := hg.symm.trans hm; simpa using this
          subst this
          rw [Log.of_append, ite_eq_left rfl, ← hp]
          exact ⟨hlt, by simp⟩
        · have h6 := g.common m i hm
          rw [Log.of_append, ite_eq_right e]
          exact ⟨h6.1, by simpa [upd_ne _ _ (other e hm)] using h6.2⟩
      · by_cases e : i = one
        · subst e
          simp only [upd_same, hp] at hb ⊢
          exact h2 hb
        · simp only [upd_ne _ _ e] at hb ⊢; exact g.apart i hi hb
      · by_cases e : i = one
        · subst e
          simp only [upd_same, hp] at hb hp'
          exact h4 hb p hp'
        · simp only [upd_ne _ _ e] at hb hp'; exact h3 i p hi e hb hp'
    have hname : k.name of here n =
        if (k1.common one).both then
          { k1 with common := upd k1.common one ⟨(k1.common one).places ++ [here], true⟩, byArray := note one [here] k1.byArray }
        else if (k1.common one).places.head?.map (fun p => of p.1) ≠ some (of here.1) ∨
            (k1.common one).places.getLast?.map (·.1) = some here.1 then
          { k1 with common := upd k1.common one ⟨(k1.common one).places ++ [here], true⟩,
                    byArray := note one ((k1.common one).places ++ [here]) k1.byArray }
        else { k1 with common := upd k1.common one ⟨(k1.common one).places ++ [here], false⟩ } := by
      simp only [Known.name, hn, ← hk1, ← h1]
    rw [hname]
    have inOld : ∀ (places : List Pos) i p, i < k1.len → i ≠ one → (k1.common i).both = true → p ∈ (k1.common i).places →
        i ∈ note one places k1.byArray p.1 := fun places i p hi _ hb hp' => mem_note.2 (.inl (g.told i p hi hb hp'))
    have within : ∀ (places : List Pos) i w, i ∈ note one places k1.byArray w → i < k1.len := fun places i w hi => by
      rcases mem_note.1 hi with h6 | ⟨h6, _⟩
      · exact g.tells i w h6
      · exact h6 ▸ hlt
    split
    · rename_i hb
      refine key true _ (by simp) (inOld _) (fun _ p hp' => mem_note.2 ?_) (within _)
      rcases List.mem_append.1 hp' with h6 | h6
      · exact .inl (g.told one p hlt hb (hp ▸ h6))
      · exact .inr ⟨rfl, here, by simp, by rw [List.mem_singleton.1 h6]⟩
    · rename_i hb
      split
      · refine key true _ (by simp) (inOld _) (fun _ p hp' => mem_note.2 (.inr ⟨rfl, p, hp ▸ hp', rfl⟩)) (within _)
      · rename_i hc
        rw [not_or, Decidable.not_not] at hc
        obtain ⟨hc1, hc2⟩ := hc
        obtain ⟨h6, h7⟩ := g.apart one hlt (by simpa using hb)
        rw [hp] at h6 h7 hc1 hc2
        refine key false _ (fun _ => ⟨fun p q hp' hq' => ?_, ?_⟩) (fun i p hi _ => g.told i p hi) (by simp) g.tells
        · -- all are the first one's module's
          obtain ⟨p0, h8, h9⟩ := Option.map_eq_some_iff.1 hc1
          have h10 : ∀ p, p ∈ L.of n ++ [here] → of p.1 = of here.1 := fun p hp' => by
            rcases List.mem_append.1 hp' with h11 | h11
            · rw [← h9]; exact h6 p p0 h11 (List.mem_of_head? h8)
            · rw [List.mem_singleton.1 h11]
          rw [h10 p hp', h10 q hq']
        · -- none is in this array
          refine List.pairwise_append.2 ⟨h7, by simp, fun p h8 q h9 e => ?_⟩
          rw [List.mem_singleton.1 h9] at e
          cases h10 : (L.of n).getLast? with
          | none => rw [List.getLast?_eq_none_iff] at h10; rw [h10] at h8; cases h8
          | some last =>
            rw [h10] at hc2
            have h11 := getLast_max (Log.ordered hL n) h8 h10
            have h12 := behind last (List.mem_of_getLast? h10)
            have : last.1 = here.1 := by
              rcases h11 with h11 | h11
              · rw [← h11, e]
              · unfold Pos.lt at h11 h12; omega
            exact hc2 (by rw [Option.map_some, this])

/-- `of` says the same of each array that has a name. -/
theorem Good.congr {of of' : Nat → O} {L : Log N} {k : Known N} (h : Good of L k) (e : ∀ p n, (p, n) ∈ L → of' p.1 = of p.1) :
    Good of' L k := by
  refine { h with apart := fun i hi hb => ?_ }
  obtain ⟨n, hn⟩ := h.its i hi
  obtain ⟨h1, h2⟩ := h.apart i hi hb
  have h3 : ∀ p, p ∈ (k.common i).places → of' p.1 = of p.1 := fun p hp => by
    rw [(h.common n i hn).2] at hp; exact e p n (Log.mem_of.1 hp)
  exact ⟨fun p q hp hq => by rw [h3 p hp, h3 q hq]; exact h1 p q hp hq, h2⟩

/-! ## Arrays, one after the other -/

/-- What `Names` has: of the array with each number whose names it has, and which. `mem`: the names in the array that lies at an address. -/
structure State (N O : Type) where
  numbers : Nat × O → Option Nat := fun _ => none
  of : Nat → O
  names : Nat → List N := fun _ => []
  len : Nat := 0
  known : Known N := {}

/-- The places and names of the array `w`. -/
def places (w : Nat) (ns : List N) : Log N := ns.zipIdx.map fun e => ((w, e.2), e.1)

/-- All that was entered. -/
def State.log (s : State N O) : Log N := (List.range s.len).flatMap fun w => places w (s.names w)

/-- `Names::enter`, for an array that isn't there; `Known::add` goes through its names. -/
def State.add (mem : Nat → List N) (s : State N O) (key : Nat × O) : State N O where
  numbers := upd s.numbers key (some s.len)
  of := upd s.of s.len key.2
  names := upd s.names s.len (mem key.1)
  len := s.len + 1
  known := (places s.len (mem key.1)).foldl (fun k e => k.name (upd s.of s.len key.2) e.1 e.2) s.known

structure Right (mem : Nat → List N) (s : State N O) : Prop where
  numbers : ∀ key w, s.numbers key = some w → w < s.len ∧ s.of w = key.2 ∧ s.names w = mem key.1
  good : Good s.of s.log s.known

theorem mem_places {w : Nat} {ns : List N} {p n} : (p, n) ∈ places w ns ↔ p.1 = w ∧ ns[p.2]? = some n := by
  obtain ⟨a, b⟩ := p
  simp only [places, List.mem_map, Prod.mk.injEq, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨n', i, h, ⟨h1, h2⟩, h3⟩; subst h1 h2 h3; exact ⟨rfl, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨n, b, h2, ⟨h1.symm, rfl⟩, rfl⟩

theorem State.mem_log {s : State N O} {p n} : (p, n) ∈ s.log ↔ p.1 < s.len ∧ (s.names p.1)[p.2]? = some n := by
  simp only [State.log, List.mem_flatMap, List.mem_range, mem_places]
  constructor
  · rintro ⟨w, h1, h2, h3⟩; subst h2; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, rfl, h2⟩

theorem places_ordered (w : Nat) (ns : List N) : Ordered ((places w ns).map (·.1)) := by
  have h : (places w ns).map (·.1) = (List.range ns.length).map fun i => (w, i) := by
    apply List.ext_getElem?; intro i
    simp only [places, List.map_map, List.getElem?_map, List.getElem?_zipIdx]
    by_cases h : i < ns.length <;> simp [h]
  rw [h, Ordered, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => .inr ⟨rfl, h⟩

theorem State.log_ordered (s : State N O) : Ordered (s.log.map (·.1)) := by
  rw [State.log, List.map_flatMap, Ordered, List.pairwise_flatMap]
  refine ⟨fun w _ => places_ordered _ _, List.pairwise_lt_range.imp fun {a b} h x hx y hy => ?_⟩
  obtain ⟨⟨x, n⟩, hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨⟨y, m⟩, hy', rfl⟩ := List.mem_map.1 hy
  exact .inl (by rw [(mem_places.1 hx').1, (mem_places.1 hy').1]; exact h)

theorem Good.fold {of : Nat → O} {L : Log N} {k : Known N} (h : Good of L k) (l : Log N) (ho : Ordered ((L ++ l).map (·.1))) :
    Good of (L ++ l) (l.foldl (fun k e => k.name of e.1 e.2) k) := by
  induction l generalizing L k with
  | nil => simpa using h
  | cons e l ih =>
    have e1 : L ++ e :: l = L ++ [e] ++ l := by simp
    rw [e1] at ho ⊢
    refine ih (h.name e.1 e.2 ?_) ho
    rw [List.map_append] at ho; exact (List.pairwise_append.1 ho).1

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a, a ∈ l → f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem Right.add {mem : Nat → List N} {s : State N O} (h : Right mem s) (key : Nat × O) : Right mem (s.add mem key) := by
  have old : ∀ {w}, w < s.len → upd s.of s.len key.2 w = s.of w ∧ upd s.names s.len (mem key.1) w = s.names w := fun hw =>
    ⟨upd_ne _ _ (Nat.ne_of_lt hw), upd_ne _ _ (Nat.ne_of_lt hw)⟩
  have hlog : (s.add mem key).log = s.log ++ places s.len (mem key.1) := by
    simp only [State.log, State.add, List.range_succ, List.flatMap_append, List.flatMap_singleton, upd_same]
    congr 1
    exact flatMap_congr fun w hw => by rw [(old (List.mem_range.1 hw)).2]
  refine ⟨fun key' w hw => ?_, ?_⟩
  · by_cases e : key' = key
    · subst e
      have : s.len = w := by simpa [State.add] using hw
      subst this
      simp [State.add]
    · have := h.numbers key' w (by simpa [State.add, upd_ne _ _ e] using hw)
      exact ⟨Nat.lt_succ_of_lt this.1, by simp only [State.add]; rw [(old this.1).1]; exact this.2.1,
        by simp only [State.add]; rw [(old this.1).2]; exact this.2.2⟩
  · rw [hlog]
    refine Good.fold (h.good.congr fun p n hp => (old (State.mem_log.1 hp).1).1) _ ?_
    rw [← hlog]; exact State.log_ordered _

/-- What an import asks for: where each array lies, whose names it has, and how many times it had theirs up to this one. -/
def keys {W : Type} [DecidableEq W] : List W → List (Nat × W) → List (Nat × (W × Nat))
  | _, [] => []
  | before, (a, w) :: l => (a, (w, before.count w + 1)) :: keys (w :: before) l

theorem keys_later {W : Type} [DecidableEq W] {before l} {key : Nat × (W × Nat)} (h : key ∈ keys before l) : before.count key.2.1 < key.2.2 := by
  induction l generalizing before with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with h | h
    · rw [h]; exact Nat.lt_succ_self _
    · have := ih h; rw [List.count_cons] at this; omega

/-- No two of its arrays have the same: even where two of its modules are one file. -/
theorem keys_apart {W : Type} [DecidableEq W] (before l) : (keys (W := W) before l).Pairwise fun x y => x.2 ≠ y.2 := by
  induction l generalizing before with
  | nil => exact .nil
  | cons a l ih =>
    refine List.pairwise_cons.2 ⟨fun y hy e => ?_, ih _⟩
    have := keys_later hy
    rw [← e, List.count_cons] at this; simp at this

/-- `Names::enter`: those that aren't there are added. -/
def State.enter (mem : Nat → List N) (s : State N O) (its : List (Nat × O)) : State N O :=
  its.foldl (fun s key => if s.numbers key = none then s.add mem key else s) s

/-- What an import has stays as it is, whatever others enter. -/
structure Grows (s s' : State N O) : Prop where
  numbers : ∀ key w, s.numbers key = some w → s'.numbers key = some w

theorem Grows.trans {s s' s'' : State N O} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' :=
  ⟨fun key w hw => h'.numbers key w (h.numbers key w hw)⟩

theorem enter_right {mem : Nat → List N} (its : List (Nat × O)) {s : State N O} (h : Right mem s) :
    Right mem (s.enter mem its) ∧ Grows s (s.enter mem its) ∧ ∀ key, key ∈ its → ∃ w, (s.enter mem its).numbers key = some w := by
  induction its generalizing s with
  | nil => exact ⟨h, ⟨fun _ _ h => h⟩, by simp⟩
  | cons key its ih =>
    have step : ∃ s', (if s.numbers key = none then s.add mem key else s) = s' ∧ Right mem s' ∧ Grows s s' ∧ ∃ w, s'.numbers key = some w := by
      cases hk : s.numbers key with
      | none =>
        refine ⟨_, rfl, by simpa using h.add key, ⟨fun key' w hw => ?_⟩, s.len, by simp [State.add]⟩
        have e : key' ≠ key := fun e => by rw [e, hk] at hw; cases hw
        simpa [State.add, upd_ne _ _ e] using hw
      | some w => exact ⟨s, by simp, h, ⟨fun _ _ h => h⟩, w, hk⟩
    obtain ⟨s', e, h1, h2, w, hw⟩ := step
    obtain ⟨h3, h4, h5⟩ := ih h1
    have e' : s.enter mem (key :: its) = s'.enter mem its := by rw [State.enter, List.foldl_cons, e]; rfl
    rw [e']
    refine ⟨h3, ⟨fun k w hk => h4.numbers k w (h2.numbers k w hk)⟩, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with hk | hk
    · exact ⟨w, h4.numbers _ _ (hk ▸ hw)⟩
    · exact h5 k hk

/-! ## What an import asks -/

/-- An import's arrays: the number of each, and how many of its names count. -/
abbrev Order := List (Nat × Nat)

/-- They were entered, they have as many names, and they are apart (`keys_apart`). -/
structure Entered (s : State N O) (order : Order) : Prop where
  there : ∀ o, o ∈ order → o.1 < s.len ∧ o.2 ≤ (s.names o.1).length
  apart : order.Pairwise fun x y => s.of x.1 ≠ s.of y.1

/-- An import that asks for what `keys` says has numbers for them, whoever entered what before and since. -/
theorem entered {W : Type} [DecidableEq W] {mem : Nat → List N} {s s' : State N (W × Nat)} (asked : List (Nat × W))
    (g : Grows (s.enter mem (keys [] asked)) s') (h' : Right mem s') {order : Order}
    (ho : order.map (fun o => some o.1) = (keys [] asked).map (s.enter mem (keys [] asked)).numbers)
    (hm : ∀ (i : Nat) (o : Nat × Nat) (key : Nat × (W × Nat)),
      order[i]? = some o → (keys [] asked)[i]? = some key → o.2 ≤ (mem key.1).length) : Entered s' order := by
  have at' : ∀ (i : Nat) (o : Nat × Nat), order[i]? = some o → ∃ key, (keys [] asked)[i]? = some key ∧ s'.numbers key = some o.1 := by
    intro i o hi
    have := congrArg (fun l => l[i]?) ho
    simp only [List.getElem?_map, hi, Option.map_some] at this
    obtain ⟨key, h1, h2⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨key, h1, g.numbers key _ h2⟩
  refine ⟨fun o hoo => ?_, List.pairwise_iff_getElem.2 fun i j hi hj hij e => ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hoo
    obtain ⟨key, h1, h2⟩ := at' i o hi
    obtain ⟨h3, _, h4⟩ := h'.numbers key _ h2
    exact ⟨h3, by rw [h4]; exact hm i o key hi h1⟩
  · obtain ⟨x, h1, h2⟩ := at' i _ (List.getElem?_eq_getElem hi)
    obtain ⟨y, h3, h4⟩ := at' j _ (List.getElem?_eq_getElem hj)
    rw [(h'.numbers x _ h2).2.1, (h'.numbers y _ h4).2.1] at e
    obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨hy, rfl⟩ := List.getElem?_eq_some_iff.1 h3
    exact List.pairwise_iff_getElem.1 (keys_apart [] asked) i j hx hy hij e

/-- `Places::of` and what `Places::those` does with a place: where it is in the import, if it's one of the import's. -/
def where? (order : Order) (p : Pos) : Option Pos :=
  (order.findIdx? fun o => o.1 = p.1).bind fun i => (order[i]?).bind fun o => if p.2 < o.2 then some (i, p.2) else none

/-- `Places::those` -/
def those (sort : List Pos → List Pos) (order : Order) (places : List Pos) : List Pos := sort (places.filterMap (where? order))

/-- Every place of an import, in its order. -/
def all (order : Order) : List Pos := order.zipIdx.flatMap fun e => (List.range e.1.2).map fun j => (e.2, j)

theorem mem_all {order : Order} {q : Pos} : q ∈ all order ↔ ∃ o, order[q.1]? = some o ∧ q.2 < o.2 := by
  obtain ⟨a, b⟩ := q
  simp only [all, List.mem_flatMap, List.mem_map, List.mem_range, Prod.exists, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq]
  constructor
  · rintro ⟨w, m, i, h, j, h1, h2, h3⟩; subst h2 h3; exact ⟨w, m, h, h1⟩
  · rintro ⟨w, m, h, h1⟩; exact ⟨w, m, a, h, b, h1, rfl, rfl⟩

theorem all_ordered (order : Order) : Ordered (all order) := by
  rw [all, Ordered, List.pairwise_flatMap]
  refine ⟨fun e _ => ?_, ?_⟩
  · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp fun h => .inr ⟨rfl, h⟩
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij x hx y hy => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    refine .inl ?_
    simp only [List.getElem_zipIdx]; omega

section Import

variable {s : State N O} {order : Order}

theorem where_some (h : Entered s order) {p q : Pos} :
    where? order p = some q ↔ ∃ o, order[q.1]? = some o ∧ o.1 = p.1 ∧ q.2 = p.2 ∧ p.2 < o.2 := by
  obtain ⟨a, b⟩ := q
  simp only [where?, Option.bind_eq_some_iff, List.findIdx?_eq_some_iff_getElem, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, h1, _⟩, o, h2, h3⟩
    split at h3
    · rename_i h4; cases h3
      rw [List.getElem?_eq_getElem hi] at h2; cases h2
      exact ⟨_, List.getElem?_eq_getElem hi, h1, rfl, h4⟩
    · cases h3
  · rintro ⟨o, h1, h2, h3, h4⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    subst h3
    refine ⟨a, ⟨hi, h2, fun j hj e => ?_⟩, _, List.getElem?_eq_getElem hi, by simp [h4]⟩
    refine List.pairwise_iff_getElem.1 h.apart j a (by omega) hi hj ?_
    rw [e, h2]

/-- The name at a place of the import. -/
def named (s : State N O) (order : Order) (q : Pos) : Option N := (order[q.1]?).bind fun o => (s.names o.1)[q.2]?

theorem named_some (h : Entered s order) {q : Pos} (hq : q ∈ all order) : ∃ n, named s order q = some n := by
  obtain ⟨o, h1, h2⟩ := mem_all.1 hq
  have h3 := (h.there o (List.mem_of_getElem? h1)).2
  exact ⟨(s.names o.1)[q.2]'(by omega), by rw [named, h1, Option.bind_some]; exact List.getElem?_eq_getElem _⟩

/-- Where the import has the name `n`, in its order: what a look at all of its names finds. -/
def its (s : State N O) (order : Order) (n : N) : List Pos := (all order).filter fun q => named s order q = some n

theorem its_ordered (n : N) : Ordered (its s order n) := (all_ordered order).sublist List.filter_sublist

theorem mem_its {q n} : q ∈ its s order n ↔ q ∈ all order ∧ named s order q = some n := by simp [its]

variable {sort : List Pos → List Pos} (hs : Sorts sort)
include hs

/-- `Places::those` of all places of a name gives the import's. -/
theorem those_right (h : Entered s order) (n : N) : those sort order (s.log.of n) = its s order n := by
  refine Ordered.eq (hs.ordered ?_) (its_ordered n) fun q => ?_
  · refine List.pairwise_filterMap.2 ((Log.ordered s.log_ordered n).nodup.imp ?_)
    intro p p' hp q hq q' hq' e
    subst e
    obtain ⟨o, h1, h2, h3, _⟩ := (where_some h).1 hq
    obtain ⟨o', h1', h2', h3', _⟩ := (where_some h).1 hq'
    rw [h1] at h1'; cases h1'
    exact hp (Prod.ext (h2.symm.trans h2') (h3.symm.trans h3'))
  · rw [those, hs.mem, List.mem_filterMap, mem_its, mem_all]
    constructor
    · rintro ⟨p, hp, hq⟩
      obtain ⟨o, h1, h2, h3, h4⟩ := (where_some h).1 hq
      have h5 := (State.mem_log.1 (Log.mem_of.1 hp)).2
      exact ⟨⟨o, h1, by omega⟩, by rw [named, h1, Option.bind_some, h2, h3]; exact h5⟩
    · rintro ⟨⟨o, h1, h2⟩, h3⟩
      rw [named, h1, Option.bind_some] at h3
      refine ⟨(o.1, q.2), Log.mem_of.2 (State.mem_log.2 ⟨(h.there o (List.mem_of_getElem? h1)).1, h3⟩), ?_⟩
      exact (where_some h).2 ⟨o, h1, rfl, rfl, h2⟩

/-- `Names::first` -/
def first (sort : List Pos → List Pos) (s : State N O) (order : Order) (n : N) : Option Pos :=
  match s.known.table n with
  | none => none
  | some (.there p) => (those sort order [p]).head?
  | some (.common one) => (those sort order (s.known.common one).places).head?

theorem first_right {mem : Nat → List N} (r : Right mem s) (h : Entered s order) (n : N) : first sort s order n = (its s order n).head? := by
  rw [← those_right hs h, first]
  cases ht : s.known.table n with
  | none =>
    have : those sort order (s.log.of n) = [] := by
      rw [r.good.none n ht, those]; exact List.perm_nil.1 ((hs.perm _).trans (by simp))
    rw [this]; rfl
  | some i => cases i with
    | there p => rw [r.good.there n p ht]
    | common one => rw [← (r.good.common n one ht).2]

/-- `Names::in_common`: `once` is `sort_unstable` and `dedup`. -/
def inCommon (sort : List Pos → List Pos) (once : List Nat → List Nat) (s : State N O) (order : Order) : List (List Pos) :=
  ((once (order.flatMap fun o => s.known.byArray o.1)).map fun one => those sort order (s.known.common one).places).filter
    fun its => 1 < its.length

/-- `sort_unstable` and `dedup`: the same numbers, each once. -/
structure Once (once : List Nat → List Nat) : Prop where
  nodup : ∀ l, (once l).Nodup
  mem : ∀ l i, i ∈ once l ↔ i ∈ l

variable {once : List Nat → List Nat} (ho : Once once)
include ho

/-- **An import is told each name that it has more than once, with all of its places, and no other.** -/
theorem in_common_right {mem : Nat → List N} (r : Right mem s) (h : Entered s order) (l : List Pos) :
    l ∈ inCommon sort once s order ↔ ∃ n, l = its s order n ∧ 1 < (its s order n).length := by
  simp only [inCommon, List.mem_filter, List.mem_map, decide_eq_true_eq, ho.mem, List.mem_flatMap]
  constructor
  · rintro ⟨⟨one, ⟨o, _, h1⟩, rfl⟩, h2⟩
    obtain ⟨n, hn⟩ := r.good.its one (r.good.tells one _ h1)
    rw [(r.good.common n one hn).2, those_right hs h] at h2 ⊢
    exact ⟨n, rfl, h2⟩
  · rintro ⟨n, rfl, h2⟩
    refine ⟨?_, h2⟩
    -- two of its places, which are the import's
    obtain ⟨q, q', l, e⟩ : ∃ q q' l, its s order n = q :: q' :: l := by
      match hl : its s order n, h2 with
      | q :: q' :: l, _ => exact ⟨q, q', l, rfl⟩
    have hq : q ∈ its s order n := by rw [e]; exact .head _
    have hq' : q' ∈ its s order n := by rw [e]; exact .tail _ (.head _)
    have hlt : q.lt q' := by have := its_ordered (s := s) (order := order) n; rw [e] at this; exact (List.pairwise_cons.1 this).1 q' (.head _)
    have at' : ∀ q, q ∈ its s order n → ∃ p, p ∈ s.log.of n ∧ where? order p = some q := fun q hq => by
      rw [← those_right hs h, those, hs.mem, List.mem_filterMap] at hq; exact hq
    obtain ⟨p, hp, h3⟩ := at' q hq
    obtain ⟨p', hp', h4⟩ := at' q' hq'
    obtain ⟨o, h5, h6, h7, _⟩ := (where_some h).1 h3
    obtain ⟨o', h5', h6', h7', _⟩ := (where_some h).1 h4
    have hne : p ≠ p' := fun e => by rw [e, h4] at h3; cases h3; exact Pos.irrefl _ hlt
    cases ht : s.known.table n with
    | none => rw [r.good.none n ht] at hp; cases hp
    | some i => cases i with
      | there p0 =>
        rw [r.good.there n p0 ht, List.mem_singleton] at hp hp'
        exact absurd (hp.trans hp'.symm) hne
      | common one =>
        obtain ⟨h8, h9⟩ := r.good.common n one ht
        have both : (s.known.common one).both = true := by
          cases hb : (s.known.common one).both with
          | true => rfl
          | false =>
            obtain ⟨h10, h11⟩ := r.good.apart one h8 hb
            rw [h9] at h10 h11
            have h12 := h10 p p' hp hp'
            -- so they're in one array of the import, which has the name once
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
            have h13 : (s.log.of n)[i].1 ≠ (s.log.of n)[j].1 := by
              rcases Nat.lt_trichotomy i j with h14 | h14 | h14
              · exact List.pairwise_iff_getElem.1 h11 i j hi hj h14
              · subst h14; exact absurd rfl hne
              · exact (List.pairwise_iff_getElem.1 h11 j i hj hi h14).symm
            obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 h5
            obtain ⟨hy, rfl⟩ := List.getElem?_eq_some_iff.1 h5'
            rw [← h6, ← h6'] at h12 h13
            rcases Nat.lt_trichotomy q.1 q'.1 with h14 | h14 | h14
            · exact absurd h12 (List.pairwise_iff_getElem.1 h.apart _ _ hx hy h14)
            · exact absurd (by simp only [h14]) h13
            · exact absurd h12.symm (List.pairwise_iff_getElem.1 h.apart _ _ hy hx h14)
        refine ⟨one, ⟨o, List.mem_of_getElem? h5, ?_⟩, by rw [h9, those_right hs h]⟩
        rw [h6]; exact r.good.told one p h8 both (h9 ▸ hp)

end Import

/-! ## The maps -/

variable {V : Type}

/-- A `Std.HashMap`: a list for each bucket, and how many entries there are. -/
structure Map (N V : Type) where
  lists : Nat → List (N × V) := fun _ => []
  size : Nat := 0

section Maps

-- Which bucket a name is in.
variable (bucket : N → Nat)

/-- `Map::cell`: what the name leads to. -/
def Map.find (m : Map N V) (n : N) : Option V := ((m.lists (bucket n)).find? fun c => c.1 = n).map (·.2)

/-- A new key goes to the head of its bucket's list (`insertIfNew`, where it's new). -/
def Map.new (m : Map N V) (n : N) (v : V) : Map N V where
  lists := upd m.lists (bucket n) ((n, v) :: m.lists (bucket n))
  size := m.size + 1

/-- `insert`, where the key is there: it and its value are put in place of the old ones. -/
def Map.put (m : Map N V) (n : N) (v : V) : Map N V :=
  { m with lists := upd m.lists (bucket n) ((m.lists (bucket n)).map fun c => if c.1 = n then (n, v) else c) }

-- What the import's entries are: the name and the value at each place.
variable (name : Pos → N) (val : Pos → V)

-- `subsumesInfo constMap new old`, which may look other names up; and whether an import fails where neither subsumes the other.
variable (S : (N → Option V) → V → V → Bool) (errors : Bool)

/-- What becomes of an entry whose name leads to `was` already, by what the map has (`get`). -/
def settle (get : N → Option V) (m : Map N V) (p : Pos) (was : V) : Except Pos (Map N V) :=
  if S get (val p) was then .ok (m.put bucket (name p) (val p))
  else if errors && !S get was (val p) then .error p
  else .ok m

/-- `finalizeImport`'s step for one entry (`insert'`, `insertIfNew`): each is looked up. -/
def leans (m : Map N V) (p : Pos) : Except Pos (Map N V) :=
  match m.find bucket (name p) with
  | none => .ok (m.new bucket (name p) (val p))
  | some was => settle bucket name val S errors (m.find bucket) m p was

/-- Those of the places `ps` before which another one has the same name. -/
def later (ps : List Pos) : List Pos := ps.filter fun p => ps.any fun q => decide (q.lt p) && decide (name q = name p)

/-- `fill`: goes through all places, with those that aren't put in, in the same order, beside it (`next_if_eq`). -/
def fill : List Pos → List Pos → Map N V → Map N V
  | [], _, m => m
  | p :: ps, l :: ls, m => if l = p then fill ps ls m else fill ps (l :: ls) (m.new bucket (name p) (val p))
  | p :: ps, [], m => fill ps [] (m.new bucket (name p) (val p))

/-- The first of these places with this name. -/
def firstOf (ps : List Pos) (n : N) : Option Pos := (ps.filter fun p => name p = n).head?

/-- `resolve`, for one of the later ones: `subsumesInfo` sees the map as it was when the entry came. -/
def resolve (ps : List Pos) (m : Map N V) (p : Pos) : Except Pos (Map N V) :=
  match m.find bucket (name p) with
  | none => .error p
  | some was =>
    let get n := match m.find bucket n, firstOf name ps n with
      | some v, some q => if q.lt p then some v else none
      | _, _ => none
    settle bucket name val S errors get m p was

theorem mem_later {ps : List Pos} {p} : p ∈ later name ps ↔ p ∈ ps ∧ ∃ q, q ∈ ps ∧ q.lt p ∧ name q = name p := by
  simp [later]

theorem later_ordered {ps : List Pos} (h : Ordered ps) : Ordered (later name ps) := h.sublist List.filter_sublist

/-- One more place at the end changes nothing for those before it. -/
theorem later_append {ps : List Pos} {p} (h : Ordered (ps ++ [p])) :
    later name (ps ++ [p]) = later name ps ++ if ∃ q, q ∈ ps ∧ name q = name p then [p] else [] := by
  have hlt : ∀ q, q ∈ ps → q.lt p := fun q hq => (List.pairwise_append.1 h).2.2 q hq p (by simp)
  have ho := (List.pairwise_append.1 h).1
  refine (later_ordered name h).eq ?_ fun q => ?_
  · refine List.pairwise_append.2 ⟨later_ordered name ho, by split <;> simp, fun q hq q' hq' => ?_⟩
    split at hq'
    · rw [List.mem_singleton.1 hq']; exact hlt q ((mem_later name).1 hq).1
    · cases hq'
  · rw [mem_later, List.mem_append, List.mem_append, mem_later]
    constructor
    · rintro ⟨h1 | h1, q', h2, h3, h4⟩
      · refine .inl ⟨h1, q', ?_, h3, h4⟩
        rcases List.mem_append.1 h2 with h2 | h2
        · exact h2
        · rw [List.mem_singleton.1 h2] at h3; exact absurd (Pos.trans h3 (hlt q h1)) (Pos.irrefl _)
      · rw [List.mem_singleton] at h1; subst h1
        have : q' ∈ ps := by
          rcases List.mem_append.1 h2 with h2 | h2
          · exact h2
          · rw [List.mem_singleton.1 h2] at h3; exact absurd h3 (Pos.irrefl _)
        exact .inr (by rw [ite_eq_left ⟨q', this, h4⟩]; simp)
    · rintro (⟨h1, q', h2, h3, h4⟩ | h1)
      · exact ⟨.inl h1, q', List.mem_append.2 (.inl h2), h3, h4⟩
      · split at h1
        · rename_i h2; obtain ⟨q', h3, h4⟩ := h2
          rw [List.mem_singleton] at h1; subst h1
          exact ⟨.inr (by simp), q', List.mem_append.2 (.inl h3), hlt q' h3, h4⟩
        · cases h1

/-- The map with those of the places put in that `ls` doesn't have. -/
def filled (ps ls : List Pos) (m : Map N V) : Map N V :=
  (ps.filter fun p => p ∉ ls).foldl (fun m p => m.new bucket (name p) (val p)) m

theorem fill_eq {ps ls : List Pos} (h : ps.Nodup) (hl : ls.Sublist ps) (m : Map N V) :
    fill bucket name val ps ls m = filled bucket name val ps ls m := by
  induction ps generalizing ls m with
  | nil => simp [fill, filled]
  | cons p ps ih =>
    rw [List.nodup_cons] at h
    cases ls with
    | nil => rw [fill, ih h.2 (List.nil_sublist _)]; simp [filled]
    | cons l ls =>
      rw [fill]
      by_cases e : l = p
      · subst e
        have hs : ls.Sublist ps := List.cons_sublist_cons.1 hl
        rw [ite_eq_left rfl, ih h.2 hs]
        have : (l :: ps).filter (fun q => q ∉ l :: ls) = ps.filter fun q => q ∉ ls := by
          rw [List.filter_cons]; simp only [List.mem_cons, true_or, not_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine List.filter_congr fun q hq => ?_
          have : q ≠ l := fun e => h.1 (e ▸ hq)
          simp [this]
        rw [filled, filled, this]
      · have hs : (l :: ls).Sublist ps := by
          cases hl with
          | cons _ h => exact h
          | cons_cons _ _ => exact absurd rfl e
        rw [ite_eq_right e, ih h.2 hs]
        have : p ∉ l :: ls := fun hp => h.1 (hs.subset hp)
        rw [filled, filled, List.filter_cons, ite_eq_left (by simpa using this)]; rfl

theorem find_new (m : Map N V) (n v n') : (m.new bucket n v).find bucket n' = if n' = n then some v else m.find bucket n' := by
  by_cases e : n' = n
  · subst e; simp [Map.find, Map.new]
  · have e' : ¬ n = n' := fun h => e h.symm
    by_cases hb : bucket n' = bucket n
    · simp [Map.find, Map.new, hb, e, e']
    · simp [Map.find, Map.new, upd_ne _ _ hb, e]

theorem find_put (m : Map N V) (n v n') :
    (m.put bucket n v).find bucket n' = if n' = n then (m.find bucket n).map fun _ => v else m.find bucket n' := by
  by_cases e : n' = n
  · subst e
    simp only [Map.find, Map.put, upd_same, ite_eq_left]
    induction m.lists (bucket n') with
    | nil => rfl
    | cons c l ih =>
      by_cases h : c.1 = n'
      · simp [h]
      · simp only [List.map_cons, h, ↓reduceIte, List.find?_cons, decide_false]; exact ih
  · rw [ite_eq_right e]
    by_cases hb : bucket n' = bucket n
    · simp only [Map.find, Map.put, hb, upd_same]
      induction m.lists (bucket n) with
      | nil => rfl
      | cons c l ih =>
        by_cases h : c.1 = n
        · have h1 : ¬ n = n' := fun h => e h.symm
          have h2 : ¬ c.1 = n' := fun h' => e (h' ▸ h)
          simp only [List.map_cons, h, ↓reduceIte, List.find?_cons, h1, decide_false]; exact ih
        · by_cases h2 : c.1 = n'
          · rw [List.map_cons, ite_eq_right h, List.find?_cons, List.find?_cons]; simp [h2]
          · simp only [List.map_cons, h, ↓reduceIte, List.find?_cons, h2, decide_false]; exact ih
    · simp [Map.find, Map.put, upd_ne _ _ hb]

/-- A key that's put in place of another one leaves a new one at the head of its list. -/
theorem put_new (m : Map N V) {n n'} (v v') (h : n ≠ n') : (m.new bucket n v).put bucket n' v' = (m.put bucket n' v').new bucket n v := by
  simp only [Map.new, Map.put, Map.mk.injEq, and_true]
  funext b
  by_cases h1 : bucket n' = bucket n
  · by_cases h2 : b = bucket n
    · subst h2; simp [h1, h]
    · simp [h1, upd_ne _ _ h2]
  · have h1' : ¬ bucket n = bucket n' := fun e => h1 e.symm
    by_cases h2 : b = bucket n
    · subst h2; simp [upd_ne _ _ h1', upd_ne _ _ h1]
    · by_cases h3 : b = bucket n'
      · subst h3; simp [upd_ne _ _ h1]
      · simp [upd_ne _ _ h2, upd_ne _ _ h3]

theorem settle_find {get m p was m'} (h : settle bucket name val S errors get m p was = .ok m') (n) :
    ((m'.find bucket n).isSome ↔ (m.find bucket n).isSome) := by
  unfold settle at h
  split at h
  · cases h; rw [find_put]; split
    · rename_i e; subst e; simp
    · rfl
  · split at h
    · cases h
    · cases h; rfl

/-- The names that Lean's map has are those of the entries so far. -/
theorem leans_has {ps : List Pos} {m m' : Map N V} (h : ps.foldlM (leans bucket name val S errors) m = .ok m') (n) :
    (m'.find bucket n).isSome ↔ (m.find bucket n).isSome ∨ ∃ q, q ∈ ps ∧ name q = n := by
  induction ps generalizing m with
  | nil => cases h; simp
  | cons p ps ih =>
    rw [List.foldlM_cons] at h
    cases hp : leans bucket name val S errors m p with
    | error e => rw [hp] at h; cases h
    | ok m1 =>
      rw [hp] at h
      rw [ih h]
      have : (m1.find bucket n).isSome ↔ (m.find bucket n).isSome ∨ name p = n := by
        unfold leans at hp
        split at hp
        · cases hp; rw [find_new]
          by_cases e : n = name p
          · simp [e]
          · have e' : ¬ name p = n := fun h => e h.symm
            simp [e, e']
        · rename_i was hw
          rw [settle_find bucket name val S errors hp n]
          constructor
          · exact .inl
          · rintro (h1 | h1)
            · exact h1
            · subst h1; simp [hw]
      rw [this]
      constructor
      · rintro ((h1 | h1) | ⟨q, h1, h2⟩)
        · exact .inl h1
        · exact .inr ⟨p, .head _, h1⟩
        · exact .inr ⟨q, .tail _ h1, h2⟩
      · rintro (h1 | ⟨q, h1, h2⟩)
        · exact .inl (.inl h1)
        · rcases List.mem_cons.1 h1 with h1 | h1
          · subst h1; exact .inl (.inr h2)
          · exact .inr ⟨q, h1, h2⟩

theorem firstOf_append (ps : List Pos) (p n) : firstOf name (ps ++ [p]) n = (firstOf name ps n).or (if name p = n then some p else none) := by
  unfold firstOf
  rw [List.filter_append, List.head?_append]
  by_cases h : name p = n <;> simp [h]

theorem firstOf_mem {ps : List Pos} {n p} (h : firstOf name ps n = some p) : p ∈ ps ∧ name p = n := by
  have := List.mem_of_head? h; simpa using this

theorem firstOf_none {ps : List Pos} {n} (h : firstOf name ps n = none) : ∀ q, q ∈ ps → name q ≠ n := by
  intro q hq e
  rw [firstOf, List.head?_eq_none_iff, List.filter_eq_nil_iff] at h
  exact h q hq (by simp [e])

/-- What `resolve` does with the later ones of `ps`, whose names aren't `n`: it's the same with one more entry `n` in the map. -/
theorem resolve_new {ps : List Pos} {p : Pos} (hlt : ∀ q, q ∈ ps → q.lt p) (hn : ∀ q, q ∈ ps → name q ≠ name p) (ls : List Pos)
    (hl : ∀ q, q ∈ ls → q ∈ ps) (m : Map N V) (hm : m.find bucket (name p) = none) :
    ls.foldlM (resolve bucket name val S errors (ps ++ [p])) (m.new bucket (name p) (val p)) =
      (ls.foldlM (resolve bucket name val S errors ps) m).map fun m => m.new bucket (name p) (val p) := by
  induction ls generalizing m with
  | nil => rfl
  | cons q ls ih =>
    have hq := hl q (.head _)
    have hnq := hn q hq
    rw [List.foldlM_cons, List.foldlM_cons]
    have step : resolve bucket name val S errors (ps ++ [p]) (m.new bucket (name p) (val p)) q =
        (resolve bucket name val S errors ps m q).map fun m => m.new bucket (name p) (val p) := by
      unfold resolve
      rw [find_new, ite_eq_right hnq]
      cases m.find bucket (name q) with
      | none => rfl
      | some was =>
        have get : (fun n => match (m.new bucket (name p) (val p)).find bucket n, firstOf name (ps ++ [p]) n with
              | some v, some q' => if q'.lt q then some v else none
              | _, _ => none) =
            fun n => match m.find bucket n, firstOf name ps n with
              | some v, some q' => if q'.lt q then some v else none
              | _, _ => none := by
          funext n
          rw [find_new, firstOf_append]
          by_cases e : n = name p
          · subst e
            have : firstOf name ps (name p) = none := by
              cases h : firstOf name ps (name p) with
              | none => rfl
              | some q' => exact absurd (firstOf_mem name h).2 (hn q' (firstOf_mem name h).1)
            rw [this, hm]
            have hnot : ¬ p.lt q := fun h => Pos.irrefl _ (Pos.trans h (hlt q hq))
            simp [hnot]
          · have e' : ¬ name p = n := fun h => e h.symm
            simp [e, e']
        simp only [get, settle]
        split
        · rw [put_new _ _ _ _ hnq.symm]; rfl
        · split <;> rfl
    rw [step]
    cases hr : resolve bucket name val S errors ps m q with
    | error e => rfl
    | ok m' =>
      refine ih (fun q hq => hl q (.tail _ hq)) m' ?_
      unfold resolve at hr
      cases hw : m.find bucket (name q) with
      | none => rw [hw] at hr; cases hr
      | some was =>
        rw [hw] at hr
        have := settle_find bucket name val S errors hr (name p)
        rw [hm] at this; simpa using this

theorem filled_none {ps : List Pos} (f : Pos → Bool) {n} (h : ∀ q, q ∈ ps → name q ≠ n) (m : Map N V) (hm : m.find bucket n = none) :
    ((ps.filter f).foldl (fun m p => m.new bucket (name p) (val p)) m).find bucket n = none := by
  induction ps generalizing m with
  | nil => exact hm
  | cons p ps ih =>
    have hp := h p (.head _)
    rw [List.filter_cons]; split
    · refine ih (fun q hq => h q (.tail _ hq)) _ ?_
      rw [find_new, ite_eq_right (fun e => hp e.symm)]; exact hm
    · exact ih (fun q hq => h q (.tail _ hq)) _ hm

/-- **The maps are the ones that Lean's inserts make, one after the other, and an import fails at the same entry.** -/
theorem maps_are_leans {ps : List Pos} (h : Ordered ps) :
    (later name ps).foldlM (resolve bucket name val S errors ps) (fill bucket name val ps (later name ps) {}) =
      ps.foldlM (leans bucket name val S errors) {} := by
  rw [fill_eq bucket name val h.nodup (ls := later name ps) List.filter_sublist]
  -- one more entry after the other
  have : ∀ r : List Pos, Ordered r.reverse →
      (later name r.reverse).foldlM (resolve bucket name val S errors r.reverse) (filled bucket name val r.reverse (later name r.reverse) {}) =
        r.reverse.foldlM (leans bucket name val S errors) {} := by
    intro r
    induction r with
    | nil => intro _; rfl
    | cons p r ih =>
      rw [List.reverse_cons]
      generalize r.reverse = ps at ih
      intro h
      have ho := (List.pairwise_append.1 h).1
      have hlt : ∀ q, q ∈ ps → q.lt p := fun q hq => (List.pairwise_append.1 h).2.2 q hq p (by simp)
      have hp : p ∉ ps := fun hp => Pos.irrefl _ (hlt p hp)
      have hp' : p ∉ later name ps := fun hp' => hp ((mem_later name).1 hp').1
      specialize ih ho
      rw [List.foldlM_append, ← ih, later_append name h]
      have none_of : ({} : Map N V).find bucket (name p) = none := rfl
      split
      · -- another one has its name
        rename_i hex
        have hf : filled bucket name val (ps ++ [p]) (later name ps ++ [p]) {} = filled bucket name val ps (later name ps) ({} : Map N V) := by
          have : (ps ++ [p]).filter (fun q => q ∉ later name ps ++ [p]) = ps.filter fun q => q ∉ later name ps := by
            rw [List.filter_append]
            have e : [p].filter (fun q => q ∉ later name ps ++ [p]) = [] := by simp
            rw [e, List.append_nil]
            refine List.filter_congr fun q hq => ?_
            have : q ≠ p := fun e => hp (e ▸ hq)
            simp [this]
          rw [filled, filled, this]
        rw [hf, List.foldlM_append]
        have hfirst : ∀ n, firstOf name (ps ++ [p]) n = firstOf name ps n := fun n => by
          rw [firstOf_append]
          cases hn : firstOf name ps n with
          | some q => rfl
          | none =>
            have : name p ≠ n := fun e => by obtain ⟨q, h1, h2⟩ := hex; exact firstOf_none name hn q h1 (h2.trans e)
            simp [this]
        have hr : resolve bucket name val S errors (ps ++ [p]) = resolve (V := V) bucket name val S errors ps := by
          funext m q; simp only [resolve, hfirst]
        rw [hr]
        cases hm : (later name ps).foldlM (resolve bucket name val S errors ps) (filled bucket name val ps (later name ps) {}) with
        | error e => rfl
        | ok m =>
          rw [hm] at ih
          have has := leans_has bucket name val S errors ih.symm
          simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
          have hw : (m.find bucket (name p)).isSome := (has _).2 (.inr hex)
          obtain ⟨was, hw⟩ := Option.isSome_iff_exists.1 hw
          have e : resolve bucket name val S errors ps m p = leans bucket name val S errors m p := by
            unfold resolve leans
            rw [hw]
            have get : (fun n => match m.find bucket n, firstOf name ps n with
                | some v, some q => if q.lt p then some v else none
                | _, _ => none) = m.find bucket := by
              funext n
              cases hn : m.find bucket n with
              | none => rfl
              | some v =>
                rcases (has n).1 (by simp [hn]) with h1 | ⟨q, h1, h2⟩
                · simp [Map.find] at h1
                · cases hq : firstOf name ps n with
                  | none => exact absurd h2 (firstOf_none name hq q h1)
                  | some q' => simp [hlt q' (firstOf_mem name hq).1]
            simp only [get]
          rw [e]
      · -- it's new
        rename_i hex
        have hn : ∀ q, q ∈ ps → name q ≠ name p := fun q hq e => hex ⟨q, hq, e⟩
        have hf : filled bucket name val (ps ++ [p]) (later name ps ++ []) {} =
            (filled bucket name val ps (later name ps) ({} : Map N V)).new bucket (name p) (val p) := by
          have : [p].filter (fun q => q ∉ later name ps) = [p] := by simp [hp']
          rw [List.append_nil, filled, filled, List.filter_append, this, List.foldl_append]; rfl
        rw [hf, List.append_nil, resolve_new bucket name val S errors hlt hn _ (fun q hq => ((mem_later name).1 hq).1) _
          (by rw [filled]; exact filled_none bucket name val _ hn _ none_of)]
        cases hm : (later name ps).foldlM (resolve bucket name val S errors ps) (filled bucket name val ps (later name ps) {}) with
        | error e => rfl
        | ok m =>
          rw [hm] at ih
          have has := leans_has bucket name val S errors ih.symm (name p)
          have hno : m.find bucket (name p) = none := by
            cases hf : m.find bucket (name p) with
            | none => rfl
            | some v =>
              rcases has.1 (by simp [hf]) with h1 | ⟨q, h1, h2⟩
              · simp [Map.find] at h1
              · exact absurd h2 (hn q h1)
          simp only [Except.map, bind, Except.bind, List.foldlM_cons, List.foldlM_nil, leans, hno]; rfl
  have := this ps.reverse (by simpa using h)
  simpa using this

end Maps

/-! ## An import -/

section OfAnImport

variable {s : State N O} {order : Order} {sort : List Pos → List Pos} (hs : Sorts sort) {once : List Nat → List Nat} (ho : Once once)

/-- `Entries::later`: of the names that are there more than once all places but the first. -/
def laterOf (sort : List Pos → List Pos) (common : List (List Pos)) : List Pos := sort (common.flatMap List.tail)

variable {name : Pos → N} (hn : ∀ q, q ∈ all order → named s order q = some (name q))
include hn

theorem its_eq (n : N) : its s order n = (all order).filter fun q => name q = n :=
  List.filter_congr fun q hq => by simp [hn q hq]

theorem firstOf_its (n : N) : (its s order n).head? = firstOf name (all order) n := by rw [its_eq hn]; rfl

/-- The places of a name but the first are those before which there's another one of it. -/
theorem mem_tail (n : N) (p : Pos) : p ∈ (its s order n).tail ↔ p ∈ later name (all order) ∧ name p = n := by
  rw [its_eq hn, mem_later]
  have h1 : Ordered ((all order).filter fun q => name q = n) := (all_ordered order).sublist List.filter_sublist
  have h2 : ∀ q, q ∈ (all order).filter (fun q => name q = n) ↔ q ∈ all order ∧ name q = n := by simp
  cases hl : (all order).filter (fun q => name q = n) with
  | nil =>
    rw [hl] at h2
    constructor
    · intro h; cases h
    · rintro ⟨⟨h3, _⟩, h4⟩; exact absurd ((h2 p).2 ⟨h3, h4⟩) (by simp)
  | cons a l =>
    rw [hl] at h1 h2
    have h3 := List.pairwise_cons.1 h1
    rw [List.tail_cons]
    constructor
    · intro h4
      obtain ⟨h5, h6⟩ := (h2 p).1 (.tail _ h4)
      obtain ⟨h7, h8⟩ := (h2 a).1 (.head _)
      exact ⟨⟨h5, a, h7, h3.1 p h4, h8.trans h6.symm⟩, h6⟩
    · rintro ⟨⟨h4, q, h5, h6, h7⟩, h8⟩
      rcases List.mem_cons.1 ((h2 p).2 ⟨h4, h8⟩) with h9 | h9
      · rcases List.mem_cons.1 ((h2 q).2 ⟨h5, h7.trans h8⟩) with h10 | h10
        · rw [h9, h10] at h6; exact absurd h6 (Pos.irrefl _)
        · rw [h9] at h6; exact absurd (Pos.trans h6 (h3.1 q h10)) (Pos.irrefl _)
      · exact h9

include hs ho

theorem inCommon_apart {mem : Nat → List N} (r : Right mem s) (h : Entered s order) :
    (inCommon sort once s order).Pairwise fun l l' => ∀ p, p ∈ l → ∀ p', p' ∈ l' → p ≠ p' := by
  refine List.Pairwise.sublist List.filter_sublist (List.pairwise_map.2 ?_)
  refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {i j} hi hj hij p hp p' hp' e => ?_) (ho.nodup _)
  subst e
  have name_of : ∀ i, i ∈ once (order.flatMap fun o => s.known.byArray o.1) →
      ∃ n, s.known.table n = some (.common i) ∧ those sort order (s.known.common i).places = its s order n := fun i hi => by
    obtain ⟨o, _, h1⟩ := List.mem_flatMap.1 ((ho.mem _ _).1 hi)
    obtain ⟨n, h2⟩ := r.good.its i (r.good.tells i _ h1)
    exact ⟨n, h2, by rw [(r.good.common n i h2).2, those_right hs h]⟩
  obtain ⟨n, h1, h2⟩ := name_of i hi
  obtain ⟨m, h3, h4⟩ := name_of j hj
  rw [h2] at hp; rw [h4] at hp'
  have e : n = m := by
    have := (mem_its.1 hp).2.symm.trans (mem_its.1 hp').2; simpa using this
  subst e
  have := h1.symm.trans h3; simp at this; exact hij this

/-- What `Entries::later` gives are the entries whose name an earlier one has. -/
theorem laterOf_right {mem : Nat → List N} (r : Right mem s) (h : Entered s order) :
    laterOf sort (inCommon sort once s order) = later name (all order) := by
  refine Ordered.eq (hs.ordered ?_) (later_ordered name (all_ordered order)) fun p => ?_
  · refine List.pairwise_flatMap.2 ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨n, h1, _⟩ := (in_common_right hs ho r h l).1 hl
      rw [h1]; exact (its_ordered n).nodup.sublist (List.tail_sublist _)
    · exact (inCommon_apart hs ho hn r h).imp fun h x hx y hy => h x (List.mem_of_mem_tail hx) y (List.mem_of_mem_tail hy)
  · rw [laterOf, hs.mem, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hp⟩
      obtain ⟨n, h1, _⟩ := (in_common_right hs ho r h l).1 hl
      rw [h1] at hp; exact ((mem_tail hn n p).1 hp).1
    · intro hp
      have hp' := (mem_tail hn (name p) p).2 ⟨hp, rfl⟩
      refine ⟨_, (in_common_right hs ho r h _).2 ⟨name p, rfl, ?_⟩, hp'⟩
      cases hl : its s order (name p) with
      | nil => rw [hl] at hp'; cases hp'
      | cons a l => rw [hl] at hp'; cases l with
        | nil => cases hp'
        | cons b l => simp

/-- **A map of an import, from what it's told, is the one that Lean's inserts make of all of its entries,** or the import fails at the same one.
`resolve` asks `Names::first` for the first place of a name. -/
theorem an_imports_map {V : Type} {mem : Nat → List N} (r : Right mem s) (h : Entered s order) (bucket : N → Nat) (val : Pos → V)
    (S : (N → Option V) → V → V → Bool) (errors : Bool) :
    let l := laterOf sort (inCommon sort once s order)
    let resolve (m : Map N V) (p : Pos) : Except Pos (Map N V) :=
      match m.find bucket (name p) with
      | none => .error p
      | some was =>
        let get n := match m.find bucket n, first sort s order n with
          | some v, some q => if q.lt p then some v else none
          | _, _ => none
        settle bucket name val S errors get m p was
    l.foldlM resolve (fill bucket name val (all order) l {}) = (all order).foldlM (leans bucket name val S errors) {} := by
  intro l resolve'
  have e : resolve' = resolve bucket name val S errors (all order) := by
    funext m p; simp only [resolve', resolve, first_right hs r h, firstOf_its hn]
  rw [e, show l = _ from laterOf_right hs ho hn r h]
  exact maps_are_leans bucket name val S errors (all_ordered order)

/-- A name is taken (spec 015 FR73) where an earlier one is another module's, unless both are constants. -/
def isTaken (module : Pos → Nat) (ir : Pos → Bool) (ps : List Pos) (p : Pos) : Bool :=
  match firstOf name ps (name p) with
  | none => false
  | some q => !(module p == module q) && (ir p || !(ps.any fun q' => decide (name q' = name p) && module q' == module q && !ir q'))

/-- `taken` -/
def taken (module : Pos → Nat) (ir : Pos → Bool) (sort : List Pos → List Pos) (common : List (List Pos)) : List Pos :=
  sort (common.flatMap fun its => match its.head? with
    | none => []
    | some q =>
      let constant := its.any fun q' => module q' == module q && !ir q'
      its.filter fun p => !(module p == module q || !ir p && constant))

/-- What `taken` gives are the entries that a look at every one finds. -/
theorem taken_right {mem : Nat → List N} (r : Right mem s) (h : Entered s order) (module : Pos → Nat) (ir : Pos → Bool) :
    taken module ir sort (inCommon sort once s order) = (all order).filter (isTaken (name := name) module ir (all order)) := by
  have any_eq : ∀ (n : N) (f : Pos → Bool), (its s order n).any f = (all order).any fun q => decide (name q = n) && f q := fun n f => by
    rw [its_eq hn, List.any_filter]
  refine Ordered.eq (hs.ordered ?_) ((all_ordered order).sublist List.filter_sublist) fun p => ?_
  · refine List.pairwise_flatMap.2 ⟨fun l hl => ?_, (inCommon_apart hs ho hn r h).imp fun h x hx y hy => ?_⟩
    · obtain ⟨n, h1, _⟩ := (in_common_right hs ho r h l).1 hl
      split
      · exact .nil
      · rw [h1]; exact (its_ordered n).nodup.sublist List.filter_sublist
    · split at hx
      · cases hx
      · split at hy
        · cases hy
        · exact h x (List.mem_filter.1 hx).1 y (List.mem_filter.1 hy).1
  · rw [taken, hs.mem, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨l, hl, hp⟩
      obtain ⟨n, h1, _⟩ := (in_common_right hs ho r h l).1 hl
      subst h1
      split at hp
      · cases hp
      · rename_i q hq
        obtain ⟨h2, h3⟩ := List.mem_filter.1 hp
        obtain ⟨h4, h5⟩ := mem_its.1 h2
        have h6 : name p = n := by have := (hn p h4).symm.trans h5; simpa using this
        subst h6
        refine ⟨h4, ?_⟩
        rw [firstOf_its hn] at hq
        rw [any_eq] at h3
        simp only [isTaken, hq]
        simp only [Bool.and_assoc] at h3 ⊢
        revert h3
        cases module p == module q <;> cases ir p <;> simp
    · rintro ⟨h2, h3⟩
      have h4 : p ∈ its s order (name p) := mem_its.2 ⟨h2, hn p h2⟩
      unfold isTaken at h3
      split at h3
      · cases h3
      · rename_i q hq
        have hq' : (its s order (name p)).head? = some q := by rw [firstOf_its hn]; exact hq
        have hne : p ≠ q := fun e => by rw [e] at h3; simp at h3
        refine ⟨_, (in_common_right hs ho r h _).2 ⟨name p, rfl, ?_⟩, ?_⟩
        · cases hl : its s order (name p) with
          | nil => rw [hl] at h4; cases h4
          | cons a l =>
            rw [hl] at h4 hq'
            cases l with
            | nil =>
              have h5 : a = q := by simpa using hq'
              have h6 : p = a := by simpa using h4
              exact absurd (h6.trans h5) hne
            | cons b l => simp
        · rw [hq']
          refine List.mem_filter.2 ⟨h4, ?_⟩
          rw [any_eq]
          simp only [Bool.and_assoc] at h3 ⊢
          revert h3
          cases module p == module q <;> cases ir p <;> simp

end OfAnImport

/-! ## An import by itself -/

section Alone

variable {V : Type} (bucket bucket' : N → Nat) (name : Pos → N) (ir : Pos → Bool) (module : Pos → Nat) (val : Pos → V)

/-- `Before`: of the entries so far that have a name, the first one, and whether one is a constant. -/
structure Before where
  first : Pos
  constant : Bool

/-- What `fill_part` has in hand: `go_through`'s table, the two maps, and the entries that it notes. -/
structure Filled (N V : Type) where
  met : N → Option Before := fun _ => none
  constants : Map N V := {}
  modules : Map N Nat := {}
  later : List Pos := []
  taken : List (Pos × Nat) := []

/-- What the table has of an entry's name behind it. -/
def Before.with (ir : Pos → Bool) (p : Pos) : Option Before → Before
  | none => ⟨p, !ir p⟩
  | some b => ⟨b.first, b.constant || !ir p⟩

/-- `go_through` and `fill_part`, for one entry. -/
def Filled.step (f : Filled N V) (p : Pos) : Filled N V :=
  let before := f.met (name p)
  let there := before.any (·.constant)
  { met := upd f.met (name p) (some (Before.with ir p before))
    constants := if ir p || there then f.constants else f.constants.new bucket (name p) (val p)
    later := if !ir p && there then f.later ++ [p] else f.later
    modules := if before.isNone then f.modules.new bucket' (name p) (module p) else f.modules
    taken := match before with
      | none => f.taken
      | some b => if module b.first ≠ module p ∧ (ir p || ir b.first) then f.taken ++ [(p, module b.first)] else f.taken }

/-- Of the entries `ps` those that are constants. -/
abbrev constantsOf (ps : List Pos) : List Pos := ps.filter fun p => !ir p

/-- What it has after the entries `ps`. -/
def Filled.after (ps : List Pos) : Filled N V := ps.foldl (Filled.step bucket bucket' name ir module val) {}

theorem filled_append {W : Type} {ps : List Pos} {p : Pos} (h : Ordered (ps ++ [p])) (v : Pos → W) :
    filled bucket name v (ps ++ [p]) (later name (ps ++ [p])) {} =
      if ∃ q, q ∈ ps ∧ name q = name p then filled bucket name v ps (later name ps) {}
      else (filled bucket name v ps (later name ps) {}).new bucket (name p) (v p) := by
  have hlt : ∀ q, q ∈ ps → q.lt p := fun q hq => (List.pairwise_append.1 h).2.2 q hq p (by simp)
  have hp : p ∉ ps := fun hp => Pos.irrefl _ (hlt p hp)
  have hp' : p ∉ later name ps := fun hp' => hp ((mem_later name).1 hp').1
  rw [later_append name h]
  split
  · have : (ps ++ [p]).filter (fun q => q ∉ later name ps ++ [p]) = ps.filter fun q => q ∉ later name ps := by
      rw [List.filter_append]
      have e : [p].filter (fun q => q ∉ later name ps ++ [p]) = [] := by simp
      rw [e, List.append_nil]
      refine List.filter_congr fun q hq => ?_
      have : q ≠ p := fun e => hp (e ▸ hq)
      simp [this]
    rw [filled, filled, this]
  · have : [p].filter (fun q => q ∉ later name ps) = [p] := by simp [hp']
    rw [List.append_nil, filled, filled, List.filter_append, this, List.foldl_append]; rfl

/-- Whether an entry of `ps` has the name `n` and is a constant. -/
def hasConstant (ps : List Pos) (n : N) : Bool := ps.any fun p => decide (name p = n) && !ir p

theorem hasConstant_iff {ps : List Pos} {n} : hasConstant name ir ps n = true ↔ ∃ q, q ∈ constantsOf ir ps ∧ name q = n := by
  simp only [hasConstant, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_filter]
  constructor
  · rintro ⟨q, h1, h2, h3⟩; exact ⟨q, ⟨h1, h3⟩, h2⟩
  · rintro ⟨q, ⟨h1, h3⟩, h2⟩; exact ⟨q, h1, h2, h3⟩

theorem not_hasConstant {ps : List Pos} {n} (h : firstOf name ps n = none) : hasConstant name ir ps n = false := by
  rw [Bool.eq_false_iff]
  intro hc
  obtain ⟨q, h1, h2⟩ := (hasConstant_iff name ir).1 hc
  exact firstOf_none name h q (List.mem_filter.1 h1).1 h2

theorem hasConstant_append {ps : List Pos} {p n} :
    hasConstant name ir (ps ++ [p]) n = (hasConstant name ir ps n || (decide (name p = n) && !ir p)) := by
  simp [hasConstant]

/-- What `Filled` is after the entries `ps`: what `fill` makes of them, and the names that are there more than once. -/
structure IsAfter (ps : List Pos) (f : Filled N V) : Prop where
  met : ∀ n, f.met n = (firstOf name ps n).map fun q => ⟨q, hasConstant name ir ps n⟩
  constants : f.constants = filled bucket name val (constantsOf ir ps) (NamesInCommon.later name (constantsOf ir ps)) {}
  later : f.later = NamesInCommon.later name (constantsOf ir ps)
  modules : f.modules = filled bucket' name module ps (NamesInCommon.later name ps) {}
  order : (f.taken.map (·.1)).Sublist ps
  taken : ∀ p m, (p, m) ∈ f.taken ↔ p ∈ ps ∧ ∃ q, firstOf name ps (name p) = some q ∧ module q = m ∧ module q ≠ module p ∧ (ir p || ir q) = true

theorem IsAfter.step {ps : List Pos} {p : Pos} {f : Filled N V} (h : Ordered (ps ++ [p])) (g : IsAfter bucket bucket' name ir module val ps f) :
    IsAfter bucket bucket' name ir module val (ps ++ [p]) (f.step bucket bucket' name ir module val p) := by
  have hlt : ∀ q, q ∈ ps → q.lt p := fun q hq => (List.pairwise_append.1 h).2.2 q hq p (by simp)
  have hp : p ∉ ps := fun hp => Pos.irrefl _ (hlt p hp)
  have there : (f.met (name p)).any (·.constant) = hasConstant name ir ps (name p) := by
    rw [g.met]
    cases hf : firstOf name ps (name p) with
    | none => rw [not_hasConstant name ir hf]; rfl
    | some q => rfl
  have hcs : constantsOf ir (ps ++ [p]) = constantsOf ir ps ++ if ir p then [] else [p] := by
    rw [constantsOf, List.filter_append]; cases hi : ir p <;> simp [hi]
  have ho : ir p = false → Ordered (constantsOf ir ps ++ [p]) := fun hi => by
    have := h.sublist (List.filter_sublist (p := fun p => !ir p) (l := ps ++ [p]))
    rw [show (ps ++ [p]).filter (fun p => !ir p) = _ from hcs, hi] at this; simpa using this
  refine ⟨fun n => ?_, ?_, ?_, ?_, ?_, fun q m => ?_⟩
  · show upd f.met (name p) (some (Before.with ir p (f.met (name p)))) n = _
    rw [firstOf_append, hasConstant_append]
    by_cases e : n = name p
    · subst e
      rw [upd_same, g.met]
      cases hf : firstOf name ps (name p) with
      | none => simp [Before.with, not_hasConstant name ir hf]
      | some q => simp [Before.with]
    · have e' : ¬ name p = n := fun h => e h.symm
      rw [upd_ne _ _ e, g.met]; simp [e']
  · simp only [Filled.step, there, g.constants]
    cases hi : ir p with
    | true => rw [hcs, hi]; simp
    | false =>
      have e : constantsOf ir (ps ++ [p]) = constantsOf ir ps ++ [p] := by rw [hcs, hi]; rfl
      rw [e, filled_append bucket name (ho hi)]
      by_cases hc : hasConstant name ir ps (name p) = true
      · rw [ite_eq_left (by simp [hc]), ite_eq_left ((hasConstant_iff name ir).1 hc)]
      · rw [ite_eq_right (by simp [hc]), ite_eq_right (fun e => hc ((hasConstant_iff name ir).2 e))]
  · simp only [Filled.step, there, g.later]
    cases hi : ir p with
    | true => rw [hcs, hi]; simp
    | false =>
      have e : constantsOf ir (ps ++ [p]) = constantsOf ir ps ++ [p] := by rw [hcs, hi]; rfl
      rw [e, later_append name (ho hi)]
      by_cases hc : hasConstant name ir ps (name p) = true
      · rw [ite_eq_left (by simp [hc]), ite_eq_left ((hasConstant_iff name ir).1 hc)]
      · rw [ite_eq_right (by simp [hc]), ite_eq_right (fun e => hc ((hasConstant_iff name ir).2 e)), List.append_nil]
  · simp only [Filled.step, g.modules, g.met]
    rw [filled_append bucket' name h]
    cases hf : firstOf name ps (name p) with
    | none => rw [ite_eq_left (by rfl), ite_eq_right (fun ⟨q, h1, h2⟩ => firstOf_none name hf q h1 h2)]
    | some q => rw [ite_eq_right (by simp), ite_eq_left ⟨q, firstOf_mem name hf⟩]
  · simp only [Filled.step]
    split
    · exact g.order.trans (List.sublist_append_left _ _)
    · split
      · rw [List.map_append]; exact g.order.append (List.Sublist.refl _)
      · exact g.order.trans (List.sublist_append_left _ _)
  · have old : ∀ q, q ∈ ps → firstOf name (ps ++ [p]) (name q) = firstOf name ps (name q) := fun q hq => by
      rw [firstOf_append]
      cases hf : firstOf name ps (name q) with
      | none => exact absurd rfl (firstOf_none name hf q hq)
      | some r => rfl
    have : (q, m) ∈ (f.step bucket bucket' name ir module val p).taken ↔ (q, m) ∈ f.taken ∨ q = p ∧ ∃ r, firstOf name ps (name p) = some r ∧
        module r = m ∧ module r ≠ module p ∧ (ir p || ir r) = true := by
      simp only [Filled.step, g.met]
      cases hf : firstOf name ps (name p) with
      | none => simp
      | some r =>
        simp only [Option.map_some]
        split
        · rename_i hc
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (h1 | ⟨h1, h2⟩)
            · exact .inl h1
            · exact .inr ⟨h1, r, rfl, h2.symm, hc⟩
          · rintro (h1 | ⟨h1, r', h2, h3, _⟩)
            · exact .inl h1
            · cases h2; exact .inr ⟨h1, h3.symm⟩
        · rename_i hc
          constructor
          · exact .inl
          · rintro (h1 | ⟨h1, r', h2, h3, h4⟩)
            · exact h1
            · cases h2; exact absurd h4 hc
    rw [this, g.taken, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, r, h2, h3⟩)
      · exact ⟨.inl h1, by rw [old q h1]; exact h2⟩
      · subst h1; exact ⟨.inr rfl, r, by rw [firstOf_append, h2]; rfl, h3⟩
    · rintro ⟨h1 | h1, r, h2, h3, h4, h5⟩
      · exact .inl ⟨h1, r, by rw [← old q h1]; exact h2, h3, h4, h5⟩
      · subst h1
        rw [firstOf_append] at h2
        cases hf : firstOf name ps (name q) with
        | none =>
          rw [hf] at h2
          have h6 : q = r := by simpa using h2
          exact absurd (h6 ▸ rfl) h4
        | some r' =>
          rw [hf] at h2
          have h6 : r' = r := by simpa using h2
          exact .inr ⟨rfl, r, by rw [h6], h3, h4, h5⟩

theorem after_right {ps : List Pos} (h : Ordered ps) :
    IsAfter bucket bucket' name ir module val ps (Filled.after bucket bucket' name ir module val ps) := by
  have : ∀ r : List Pos, Ordered r.reverse →
      IsAfter bucket bucket' name ir module val r.reverse (Filled.after bucket bucket' name ir module val r.reverse) := by
    intro r
    induction r with
    | nil => intro _; exact ⟨fun _ => rfl, rfl, rfl, rfl, .slnil, by simp [Filled.after]⟩
    | cons p r ih =>
      intro h
      rw [List.reverse_cons] at h ⊢
      rw [Filled.after, List.foldl_append]
      exact (ih (List.pairwise_append.1 h).1).step bucket bucket' name ir module val h
  have := this ps.reverse (by simpa using h)
  simpa using this

/-! ### By parts of the buckets -/

/-- The entries of `ps` whose names are in one part. (`in_ n`: whether the name `n` is.) -/
abbrev partOf (in_ : N → Bool) (ps : List Pos) : List Pos := ps.filter fun p => in_ (name p)

theorem firstOf_part (in_ : N → Bool) (ps : List Pos) {n : N} (h : in_ n = true) : firstOf name (partOf name in_ ps) n = firstOf name ps n := by
  rw [firstOf, firstOf, List.filter_filter]
  congr 1
  refine List.filter_congr fun q _ => ?_
  by_cases e : name q = n <;> simp [e, h]

/-- Which of a part's entries have an earlier one of their name is what it is among all. -/
theorem later_part (in_ : N → Bool) (ps : List Pos) : later name (partOf name in_ ps) = partOf name in_ (later name ps) := by
  rw [later, partOf, later, partOf, List.filter_filter, List.filter_filter]
  refine List.filter_congr fun p hp => ?_
  cases hi : in_ (name p) with
  | false => simp
  | true =>
    simp only [Bool.and_true, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, ⟨h1, _⟩, h2, h3⟩; exact ⟨q, h1, h2, h3⟩
    · rintro ⟨q, h1, h2, h3⟩; exact ⟨q, ⟨h1, by rw [h3]; exact hi⟩, h2, h3⟩

/-- The buckets of a part are filled as they are where all entries go in one after the other: its entries are all that go there. -/
theorem lists_part {W : Type} (in_ : N → Bool) (own : Nat → Bool) (ho : ∀ p : Pos, own (bucket (name p)) = in_ (name p)) (v : Pos → W) (ps ls : List Pos)
    {b : Nat} (hb : own b = true) :
    (filled bucket name v (partOf name in_ ps) (partOf name in_ ls) {}).lists b = (filled bucket name v ps ls {}).lists b := by
  have : ∀ (l : List Pos) (m m' : Map N W), m.lists b = m'.lists b →
      ((l.filter fun p => in_ (name p)).foldl (fun m p => m.new bucket (name p) (v p)) m).lists b =
        (l.foldl (fun m p => m.new bucket (name p) (v p)) m').lists b := by
    intro l
    induction l with
    | nil => intro m m' h; exact h
    | cons p l ih =>
      intro m m' h
      rw [List.filter_cons]
      split
      · refine ih _ _ ?_
        by_cases e : b = bucket (name p)
        · subst e; simp [Map.new, h]
        · simp [Map.new, upd_ne _ _ e, h]
      · rename_i hp
        refine ih _ _ ?_
        have e : b ≠ bucket (name p) := fun e => hp (by rw [← ho p, ← e]; exact hb)
        simp [Map.new, upd_ne _ _ e, h]
  rw [filled, filled]
  have e : ((partOf name in_ ps).filter fun p => p ∉ partOf name in_ ls) = (ps.filter fun p => p ∉ ls).filter fun p => in_ (name p) := by
    rw [partOf, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    simp only [List.mem_filter, not_and, Bool.not_eq_true]
    cases hi : in_ (name p) <;> simp
  rw [e]
  exact this _ _ _ rfl

/-- `Parts::first`: a look through the part that a name is in finds the first one of all. (`resolve` asks for the first constant with a name.) -/
theorem first_in_part (in_ : N → Bool) (ps : List Pos) {n : N} (h : in_ n = true) :
    firstOf name (constantsOf ir (partOf name in_ ps)) n = firstOf name (constantsOf ir ps) n := by
  have : constantsOf ir (partOf name in_ ps) = partOf name in_ (constantsOf ir ps) := by
    rw [constantsOf, partOf, constantsOf, partOf, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun p _ => Bool.and_comm _ _
  rw [this]; exact firstOf_part name in_ _ h

theorem filled_size {W : Type} (v : Pos → W) (ps ls : List Pos) : (filled bucket name v ps ls {}).size = (ps.filter fun p => p ∉ ls).length := by
  have : ∀ (l : List Pos) (m : Map N W), (l.foldl (fun m p => m.new bucket (name p) (v p)) m).size = m.size + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro m; rw [List.foldl_cons, ih, List.length_cons]; simp only [Map.new]; omega
  rw [filled, this]; simp

/-- The parts' keys together are the map's: each name is in one part, and none in two. -/
theorem sizes_right {W : Type} {Part : Type} (parts : List Part) (in_ : Part → N → Bool)
    (one : ∀ n, (parts.filter fun t => in_ t n).length = 1) (v : Pos → W) {ps : List Pos} (ordered : Ordered ps) :
    (parts.map fun t => (filled bucket name v (partOf name (in_ t) ps) (later name (partOf name (in_ t) ps)) {}).size).sum =
      (fill bucket name v ps (later name ps) {}).size := by
  rw [fill_eq bucket name v ordered.nodup (ls := later name ps) List.filter_sublist, filled_size]
  have e : ∀ t, (filled bucket name v (partOf name (in_ t) ps) (later name (partOf name (in_ t) ps)) {}).size =
      ((ps.filter fun p => p ∉ later name ps).filter fun p => in_ t (name p)).length := fun t => by
    rw [filled_size, later_part, partOf, List.filter_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun p _ => ?_
    simp only [List.mem_filter, not_and, Bool.not_eq_true]
    cases hi : in_ t (name p) <;> simp
  rw [List.map_congr_left fun t _ => e t]
  generalize ps.filter (fun p => p ∉ later name ps) = l
  induction l with
  | nil =>
    induction parts with
    | nil => rfl
    | cons t ts _ => simp only [List.filter_nil, List.length_nil]; clear one; induction t :: ts <;> simp_all
  | cons p l ih =>
    have step : ∀ (ts : List Part), (ts.map fun t => ((p :: l).filter fun p => in_ t (name p)).length).sum =
        (ts.map fun t => (l.filter fun p => in_ t (name p)).length).sum + (ts.filter fun t => in_ t (name p)).length := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts iht =>
        rw [List.map_cons, List.sum_cons, iht, List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons (xs := ts)]
        cases in_ t (name p) <;> simp <;> omega
    rw [step, ih, one, List.length_cons]

/-- What `fill_part` finds taken is what `taken` does: a module's constants come before the names of its IR, so that the first one of a name is a constant
where its module has a constant with it. -/
theorem taken_alike {ps : List Pos} (ordered : Ordered ps)
    (first : ∀ p q, p ∈ ps → q ∈ ps → module p = module q → ir p = false → ir q = true → p.lt q) (p : Pos) :
    isTaken (name := name) module ir ps p = true ↔
      ∃ q, firstOf name ps (name p) = some q ∧ module q ≠ module p ∧ (ir p || ir q) = true := by
  unfold isTaken
  cases hf : firstOf name ps (name p) with
  | none => simp
  | some q =>
    obtain ⟨hq, hn⟩ := firstOf_mem name hf
    have none_before : ∀ r, r ∈ ps → name r = name p → ¬ r.lt q := fun r hr he hl => by
      have h1 : r ∈ ps.filter fun p' => name p' = name p := by simp [hr, he]
      rw [firstOf] at hf
      have h2 : Ordered (ps.filter fun p' => name p' = name p) := ordered.sublist List.filter_sublist
      cases hl' : ps.filter fun p' => name p' = name p with
      | nil => rw [hl'] at h1; cases h1
      | cons a l =>
        rw [hl'] at h1 h2 hf
        have h3 : a = q := by simpa using hf
        subst h3
        rcases List.mem_cons.1 h1 with h4 | h4
        · subst h4; exact Pos.irrefl _ hl
        · exact Pos.irrefl _ (Pos.trans hl ((List.pairwise_cons.1 h2).1 r h4))
    have h3 : (ps.any fun q' => decide (name q' = name p) && module q' == module q && !ir q') = !ir q := by
      cases hi : ir q with
      | false => exact List.any_eq_true.2 ⟨q, hq, by simp [hn, hi]⟩
      | true =>
        rw [Bool.not_true, Bool.eq_false_iff]
        intro ha
        obtain ⟨r, h4, h5⟩ := List.any_eq_true.1 ha
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h5
        exact none_before r h4 h5.1.1 (first r q h4 hq h5.1.2 h5.2 hi)
    simp only [Option.some.injEq, exists_eq_left', h3, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    exact and_congr_left fun _ => ⟨fun h e => h e.symm, fun h e => h e.symm⟩

/-- A map put together from its parts: of each bucket the list that the part made whose bucket it is. -/
def together {Part W : Type} (parts : List Part) (own : Part → Nat → Bool) (of : Part → Map N W) : Map N W where
  lists b := ((parts.find? fun t => own t b).map fun t => (of t).lists b).getD []
  size := (parts.map fun t => (of t).size).sum

theorem filled_empty {W : Type} (v : Pos → W) (ps ls : List Pos) {b : Nat} (h : ∀ p, p ∈ ps → bucket (name p) ≠ b) :
    (filled bucket name v ps ls {}).lists b = [] := by
  have : ∀ (l : List Pos) (m : Map N W), (∀ p, p ∈ l → bucket (name p) ≠ b) → m.lists b = [] →
      (l.foldl (fun m p => m.new bucket (name p) (v p)) m).lists b = [] := by
    intro l
    induction l with
    | nil => intro m _ h; exact h
    | cons p l ih =>
      intro m h' hm
      refine ih _ (fun q hq => h' q (.tail _ hq)) ?_
      show upd m.lists (bucket (name p)) _ b = []
      rw [upd_ne _ _ (fun e => h' p (.head _) e.symm)]; exact hm
  exact this _ _ (fun p hp => h p (List.mem_filter.1 hp).1) rfl

/-- Each name is in just one of the parts. -/
abbrev Splits {Part : Type} (parts : List Part) (in_ : Part → N → Bool) : Prop := ∀ n, (parts.filter fun t => in_ t n).length = 1

theorem Splits.some {Part : Type} {parts : List Part} {in_ : Part → N → Bool} (one : Splits parts in_) (n : N) : ∃ t, t ∈ parts ∧ in_ t n = true := by
  cases h : parts.filter fun t => in_ t n with
  | nil => have := one n; rw [h] at this; cases this
  | cons t l => have : t ∈ parts.filter fun t => in_ t n := by rw [h]; exact .head _
                exact ⟨t, List.mem_filter.1 this⟩

/-- No name is in two. -/
theorem Splits.apart {Part : Type} {parts : List Part} {in_ : Part → N → Bool} (one : Splits parts in_) :
    parts.Pairwise fun t t' => ∀ n, ¬ (in_ t n = true ∧ in_ t' n = true) := by
  have : ∀ ts : List Part, (∀ n, (ts.filter fun t => in_ t n).length ≤ 1) → ts.Pairwise fun t t' => ∀ n, ¬ (in_ t n = true ∧ in_ t' n = true) := by
    intro ts
    induction ts with
    | nil => intro _; exact .nil
    | cons t ts ih =>
      intro hl
      refine List.pairwise_cons.2 ⟨fun t' ht' n hn => ?_, ih fun n => ?_⟩
      · have h1 := hl n
        rw [List.filter_cons, ite_eq_left hn.1, List.length_cons] at h1
        have h2 : t' ∈ ts.filter fun t => in_ t n := List.mem_filter.2 ⟨ht', hn.2⟩
        have := List.length_pos_of_mem h2; omega
      · refine Nat.le_trans ?_ (hl n)
        rw [List.filter_cons]; split
        · rw [List.length_cons]; omega
        · exact Nat.le_refl _
  exact this parts fun n => Nat.le_of_eq (one n)

/-- What's put together of the parts is the map that `fill` makes of all entries in one go. -/
theorem together_right {Part W : Type} (parts : List Part) (in_ : Part → N → Bool) (own : Part → Nat → Bool) (one : Splits parts in_)
    (h : ∀ t p, own t (bucket (name p)) = in_ t (name p)) (v : Pos → W) {ps : List Pos} (ordered : Ordered ps) :
    together parts own (fun t => filled bucket name v (partOf name (in_ t) ps) (later name (partOf name (in_ t) ps)) {}) =
      fill bucket name v ps (later name ps) {} := by
  have hf := fill_eq bucket name v ordered.nodup (ls := later name ps) List.filter_sublist {}
  have hs := sizes_right bucket name parts in_ one v ordered
  rw [hf] at hs ⊢
  have hl : (together parts own (fun t => filled bucket name v (partOf name (in_ t) ps) (later name (partOf name (in_ t) ps)) {})).lists =
      (filled bucket name v ps (later name ps) {}).lists := by
    funext b
    simp only [together]
    cases hb : parts.find? fun t => own t b with
    | some t =>
      have hb' : own t b = true := by simpa using List.find?_some hb
      rw [Option.map_some, Option.getD_some, later_part]
      exact lists_part bucket name (in_ t) (own t) (h t) v _ _ hb'
    | none =>
      rw [Option.map_none, Option.getD_none]
      refine (filled_empty bucket name v _ _ fun p _ e => ?_).symm
      obtain ⟨t, h1, h2⟩ := one.some (name p)
      have := List.find?_eq_none.1 hb t h1
      rw [← e, h t p, h2] at this; exact this rfl
  have eta : ∀ m m' : Map N W, m.lists = m'.lists → m.size = m'.size → m = m' := by
    rintro ⟨l, n⟩ ⟨l', n'⟩ h1 h2; simp only at h1 h2; rw [h1, h2]
  exact eta _ _ hl hs

variable {Part : Type} (parts : List Part) (in_ : Part → N → Bool) (own own' : Part → Nat → Bool)
variable (S : (N → Option V) → V → V → Bool) (errors : Bool) {sort : List Pos → List Pos}

/-- `Parts::first`: the first constant with the name, looked for in the name's part alone. -/
def firstInPart (ps : List Pos) (n : N) : Option Pos :=
  (parts.find? fun t => in_ t n).bind fun t => firstOf name (constantsOf ir (partOf name (in_ t) ps)) n

/-- **The constants' map of an import that nobody told anything is the one that Lean's inserts make of all of its constants, one after the other,** or both
fail, at the same one. `ps`: its names in order, each a constant's or an IR's. -/
theorem an_import_alone (hs : Sorts sort) (one : Splits parts in_) (h : ∀ t p, own t (bucket (name p)) = in_ t (name p)) {ps : List Pos}
    (ordered : Ordered ps) :
    let of t := Filled.after bucket bucket' name ir module val (partOf name (in_ t) ps)
    let resolve (m : Map N V) (p : Pos) : Except Pos (Map N V) :=
      match m.find bucket (name p) with
      | none => .error p
      | some was =>
        let get n := match m.find bucket n, firstInPart name ir parts in_ ps n with
          | some v, some q => if q.lt p then some v else none
          | _, _ => none
        settle bucket name val S errors get m p was
    (sort (parts.flatMap fun t => (of t).later)).foldlM resolve (together parts own fun t => (of t).constants) =
      (constantsOf ir ps).foldlM (leans bucket name val S errors) {} := by
  intro of resolve'
  have oc : Ordered (constantsOf ir ps) := ordered.sublist List.filter_sublist
  have g : ∀ t, IsAfter bucket bucket' name ir module val (partOf name (in_ t) ps) (of t) := fun t =>
    after_right bucket bucket' name ir module val (ordered.sublist List.filter_sublist)
  have swap : ∀ t, constantsOf ir (partOf name (in_ t) ps) = partOf name (in_ t) (constantsOf ir ps) := fun t => by
    rw [constantsOf, partOf, constantsOf, partOf, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun p _ => Bool.and_comm _ _
  have hf : ∀ n, firstInPart name ir parts in_ ps n = firstOf name (constantsOf ir ps) n := fun n => by
    obtain ⟨t, h1, h2⟩ := one.some n
    unfold firstInPart
    cases hb : parts.find? fun t => in_ t n with
    | none => exact absurd h2 (List.find?_eq_none.1 hb t h1)
    | some t => exact first_in_part name ir (in_ t) ps (by simpa using List.find?_some hb)
  have hr : resolve' = resolve bucket name val S errors (constantsOf ir ps) := by
    funext m p; simp only [resolve', resolve, hf]
  have hm : (together parts own fun t => (of t).constants) = fill bucket name val (constantsOf ir ps) (later name (constantsOf ir ps)) {} := by
    rw [← together_right bucket name parts in_ own one h val oc]
    congr 1; funext t; rw [(g t).constants, swap]
  have hl : sort (parts.flatMap fun t => (of t).later) = later name (constantsOf ir ps) := by
    have e : ∀ t, (of t).later = partOf name (in_ t) (later name (constantsOf ir ps)) := fun t => by rw [(g t).later, swap, later_part]
    refine Ordered.eq (hs.ordered ?_) (later_ordered name oc) fun p => ?_
    · refine List.pairwise_flatMap.2 ⟨fun t _ => ?_, ?_⟩
      · rw [e]; exact (later_ordered name oc).nodup.sublist List.filter_sublist
      · refine one.apart.imp fun {t t'} hn x hx y hy exy => ?_
        subst exy
        rw [e] at hx hy
        exact hn (name x) ⟨(List.mem_filter.1 hx).2, (List.mem_filter.1 hy).2⟩
    · rw [hs.mem, List.mem_flatMap]
      constructor
      · rintro ⟨t, _, hp⟩; rw [e] at hp; exact (List.mem_filter.1 hp).1
      · intro hp
        obtain ⟨t, h1, h2⟩ := one.some (name p)
        exact ⟨t, h1, by rw [e]; exact List.mem_filter.2 ⟨hp, h2⟩⟩
  rw [hr, hm, hl]
  exact maps_are_leans bucket name val S errors oc

/-- `const2ModIdx`: with `insertIfNew` the first one of a name stays, so nothing is left to settle behind `fill`. -/
theorem insert_if_new {W : Type} (v : Pos → W) {ps : List Pos} (ordered : Ordered ps) :
    ps.foldlM (leans bucket name v (fun _ _ _ => false) false) {} = .ok (fill bucket name v ps (later name ps) {}) := by
  rw [fill_eq bucket name v ordered.nodup (ls := later name ps) List.filter_sublist]
  have : ∀ r : List Pos, Ordered r.reverse →
      r.reverse.foldlM (leans bucket name v (fun _ _ _ => false) false) {} = .ok (filled bucket name v r.reverse (later name r.reverse) {}) := by
    intro r
    induction r with
    | nil => intro _; rfl
    | cons p r ih =>
      intro h
      rw [List.reverse_cons] at h ⊢
      have ih := ih (List.pairwise_append.1 h).1
      have has := leans_has bucket name v _ _ ih (name p)
      rw [List.foldlM_append, ih, filled_append bucket name h]
      simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, leans, settle]
      cases hf : (filled bucket name v r.reverse (later name r.reverse) {}).find bucket (name p) with
      | none =>
        rw [ite_eq_right (fun e => by have := has.2 (.inr e); rw [hf] at this; cases this)]; rfl
      | some was =>
        rcases has.1 (by rw [hf]; rfl) with h1 | h1
        · simp [Map.find] at h1
        · rw [ite_eq_left h1]; rfl
  have := this ps.reverse (by simpa using ordered)
  simpa using this

/-- **Its `const2ModIdx` is Lean's, and the names that are told as taken are those that a look at every name finds,** each with the module that has it first.
(`first`: of a module the constants come before the names of its IR.) -/
theorem an_import_alone_modules (hs : Sorts sort) (one : Splits parts in_) (h : ∀ t p, own' t (bucket' (name p)) = in_ t (name p)) {ps : List Pos}
    (ordered : Ordered ps) (first : ∀ p q, p ∈ ps → q ∈ ps → module p = module q → ir p = false → ir q = true → p.lt q) :
    let of t := Filled.after bucket bucket' name ir module val (partOf name (in_ t) ps)
    ps.foldlM (leans bucket' name module (fun _ _ _ => false) false) {} = .ok (together parts own' fun t => (of t).modules) ∧
      sort (parts.flatMap fun t => (of t).taken.map (·.1)) = ps.filter (isTaken (name := name) module ir ps) ∧
      ∀ t p m, t ∈ parts → (p, m) ∈ (of t).taken → (firstOf name ps (name p)).map module = some m := by
  intro of
  have g : ∀ t, IsAfter bucket bucket' name ir module val (partOf name (in_ t) ps) (of t) := fun t =>
    after_right bucket bucket' name ir module val (ordered.sublist List.filter_sublist)
  have ht : ∀ t p m, (p, m) ∈ (of t).taken → in_ t (name p) = true ∧ p ∈ ps ∧ ∃ q, firstOf name ps (name p) = some q ∧
      module q = m ∧ module q ≠ module p ∧ (ir p || ir q) = true := fun t p m hp => by
    obtain ⟨h1, q, h2, h3⟩ := ((g t).taken p m).1 hp
    obtain ⟨h4, h5⟩ := List.mem_filter.1 h1
    exact ⟨h5, h4, q, by rw [← firstOf_part name (in_ t) ps h5]; exact h2, h3⟩
  refine ⟨?_, ?_, fun t p m _ hp => ?_⟩
  · rw [insert_if_new bucket' name module ordered, ← together_right bucket' name parts in_ own' one h module ordered]
    congr 2; funext t; rw [(g t).modules]
  · refine Ordered.eq (hs.ordered ?_) (ordered.sublist List.filter_sublist) fun p => ?_
    · refine List.pairwise_flatMap.2 ⟨fun t _ => ?_, one.apart.imp fun {t t'} hn x hx y hy exy => ?_⟩
      · exact Ordered.nodup (ordered.sublist ((g t).order.trans List.filter_sublist))
      · subst exy
        obtain ⟨⟨_, m⟩, h1, rfl⟩ := List.mem_map.1 hx
        obtain ⟨⟨_, m'⟩, h2, e⟩ := List.mem_map.1 hy
        simp only at e; subst e
        exact hn _ ⟨(ht t _ m h1).1, (ht t' _ m' h2).1⟩
    · rw [hs.mem, List.mem_flatMap, List.mem_filter, taken_alike name ir module ordered first p]
      constructor
      · rintro ⟨t, _, hp⟩
        obtain ⟨⟨_, m⟩, h1, rfl⟩ := List.mem_map.1 hp
        obtain ⟨_, h2, q, h3, _, h4⟩ := ht t _ m h1
        exact ⟨h2, q, h3, h4⟩
      · rintro ⟨h1, q, h2, h3⟩
        obtain ⟨t, h4, h5⟩ := one.some (name p)
        refine ⟨t, h4, List.mem_map.2 ⟨(p, module q), ((g t).taken p _).2 ⟨List.mem_filter.2 ⟨h1, h5⟩, q, ?_, rfl, h3⟩, rfl⟩⟩
        rw [firstOf_part name (in_ t) ps h5]; exact h2
  · obtain ⟨_, _, q, h1, h2, _⟩ := ht t p m hp
    rw [h1, Option.map_some, h2]

end Alone

/-! ### Which part -/

/-- In which of `2 ^ bits` parts a name is, by what says in which bucket it is. -/
def part (low bits : Nat) (short : Nat) : Nat := short / 2 ^ low % 2 ^ bits

/-- A map's bucket is in the part that its names are in, however many buckets it has beyond the least map's `2 ^ (low + bits)`. -/
theorem part_of_bucket (low bits more short : Nat) : part low bits (short % 2 ^ (low + bits + more)) = part low bits short := by
  unfold part
  rw [show low + bits + more = low + (bits + more) by omega, Nat.pow_add, ← Nat.mod_mul_right_div_self, Nat.pow_add 2 bits more,
    Nat.mod_mod_of_dvd _ ⟨2 ^ more, by rw [Nat.mul_assoc]⟩, Nat.mod_mul_right_div_self]

/-- `Parts::buckets`: from `t * 2 ^ low` on, `2 ^ low` of every `2 ^ (low + bits)`. -/
theorem buckets_of_part (low bits t b : Nat) (ht : t < 2 ^ bits) :
    part low bits b = t ↔ ∃ i, i * 2 ^ (low + bits) + t * 2 ^ low ≤ b ∧ b < i * 2 ^ (low + bits) + t * 2 ^ low + 2 ^ low := by
  have h1 : 0 < 2 ^ low := Nat.two_pow_pos _
  have h2 : ∀ i, i * 2 ^ (low + bits) + t * 2 ^ low = (i * 2 ^ bits + t) * 2 ^ low := fun i => by
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm bits low]
  unfold part
  constructor
  · intro h
    refine ⟨b / 2 ^ low / 2 ^ bits, ?_⟩
    have h3 : b / 2 ^ low / 2 ^ bits * 2 ^ bits + t = b / 2 ^ low := by
      rw [← h, Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [h2, h3]
    exact ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_div_mul_add (a := b) h1; omega⟩
  · rintro ⟨i, h3, h4⟩
    rw [h2] at h3 h4
    have h5 : b / 2 ^ low = i * 2 ^ bits + t := by
      refine Nat.div_eq_of_lt_le h3 ?_
      rw [Nat.succ_mul]; exact h4
    rw [h5, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- Each name is in just one of `2 ^ bits` parts, whatever says in which bucket it is: what `Splits` asks. -/
theorem splits_by_bits (low bits : Nat) (short : N → Nat) : Splits (List.range (2 ^ bits)) fun t n => decide (part low bits (short n) = t) := by
  intro n
  show ((List.range (2 ^ bits)).filter fun t => decide (part low bits (short n) = t)).length = 1
  have h : part low bits (short n) < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos _)
  generalize part low bits (short n) = a at h
  have : ∀ k, ((List.range k).filter fun t => decide (a = t)).length = if a < k then 1 else 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases e : a = k
      · subst e; simp
      · have h1 : a < k + 1 ↔ a < k := by omega
        simp [e, h1]
  exact (this _).trans (ite_eq_left h)

/-- And a part's buckets are those of its names, in each map that has the least one's `2 ^ (low + bits)` or more: what `an_import_alone` asks. -/
theorem own_by_bits (low bits more short t : Nat) :
    decide (part low bits (short % 2 ^ (low + bits + more)) = t) = decide (part low bits short = t) := by rw [part_of_bucket]

/-! ## Which bucket -/

/-- `Buckets::index`: of so many buckets, a power of two, by the hash that `scrambleHash` gives. -/
def index (count scrambled : Nat) : Nat := scrambled &&& (count - 1)

/-- `Buckets::short` is that for 2^32 buckets, and `Buckets::of_short` the same again for as many as there are, which are no more. -/
theorem of_short (k scrambled : Nat) (h : k ≤ 32) : index (2 ^ k) (index (2 ^ 32) scrambled) = index (2 ^ k) scrambled := by
  simp only [index, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

end NamesInCommon

#print axioms NamesInCommon.enter_right
#print axioms NamesInCommon.entered
#print axioms NamesInCommon.an_imports_map
#print axioms NamesInCommon.taken_right
#print axioms NamesInCommon.an_import_alone
#print axioms NamesInCommon.an_import_alone_modules
#print axioms NamesInCommon.splits_by_bits
#print axioms NamesInCommon.own_by_bits
#print axioms NamesInCommon.buckets_of_part
#print axioms NamesInCommon.of_short

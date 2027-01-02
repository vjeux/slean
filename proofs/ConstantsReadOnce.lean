/-!
# An import's constants are read once for all files (`ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs`, spec 014 FR118)

The kernel reads an imported constant that it needs from Lean's objects into a store of its session's, where each term has a number. Files that begin with one import read the same constants again and again. Now what a session has
read by itself is read once more, for all: one thread at a time reads it into a store of its own, and from time to time that's frozen as a *version*, with which stores begin that are made later. So which constants a session finds
there, and by which numbers, goes by what other files have asked for before. That may change no answer.

**What's shown,** for any constants, any number of sessions, stores and threads, whatever they ask for and hand in, and any order of their steps:

* `Reader.it_gets_what_it_would_read`: a session gets each constant as it would read it by itself, by the numbers of its own table where it has metadata. What the others did tells it nothing: a session leaves only names, and whoever
  reads for all takes the constants from the import's own map.
* `Stores.it_begins_with_the_same`, `Stores.what_is_there_stays`: a store that begins with a version has at each number what that has, and has it there for as long as it lives. Nobody writes there: whoever goes on from that version, or
  begins with it too, has chunks of his own.
* `Stores.one_number_for_a_term`, `Stores.found_is_there`: a node has one number in a store, one of the version's or one of its own, and is found by it. So **two numbers are one exactly where the terms are**
  (`Stores.numbers_are_one_where_terms_are`), in this store as in one that has read everything itself. The kernel and `Meta` compare terms by their numbers, and never ask which one is less but to put a pair in order.

## What a step is

*Stores.* Whoever has a store asks for a term by its node: what the node has itself, and its parts' numbers. If it's found, it's that one. Else it gets a number that nobody has, by the store's counter, and is written there. That's one step
here. In the code two threads that come with the same node wait for each other, by the lock of the index's part, and the version's index, which is asked before that, isn't written any more. Terms, levels, names, texts and lists
of levels have each their own numbers, and all of this alike; what an entry has outside its chunk, a text's bytes, goes with the chunk (`Data::drop`).

*The reader.* What a session hands in is a list of names, any at all. One after another is read by whoever has the lock, and `Next.read` is the code's function, line for line. What he has read he publishes, or he doesn't come to the end, for a
panic, and nobody reads for all after that. A region can be freed at any moment: from then on the map isn't asked, and nobody begins with a version. (A free waits for who's in the middle of reading a constant, `proofs/FreedRegions.lean`.)

## What it takes for granted, and who sees to that

* **The import's map stays as it is.** It's the one that slean's import made (spec 014 FR105), found by its identity (`proofs/KnownInParts.lean`), and its objects are of regions, or stay for good like these: nobody writes there. A session's store is
  of one map: with another one it begins anew (`adopt_imports`), and only one of this map gets a version (`Known::of`).
* **What's read of a constant goes by its object alone** (`Lean.states`, `Lean.value`): the walk is one function for whoever reads (`proofs/ReadByRows.lean`), and what it gives is a tree of nodes. What isn't terms alone gets a number of the
  reader's own table, for metadata or for a field past 2^31: that table is empty before each constant is read for all, and whoever does that remembers no term from the one before (`Lean.plain`).
  A term whose object says something else of itself than its parts make (spec 014 FR119) is none to the kernel, and to a question of `Meta`'s it's what its parts make (`Reader::by_parts`). Whoever reads for
  all reads as the kernel does, so a constant with such a term is in no version. So what's shown holds for the kernel's reading and for `Meta`'s, each with its own `Lean.states` and `Lean.value`, and
  with the kernel's `Lean.plain` and `Lean.plainValue` for both: of what those are true of, both read the same.
* **A version lives as long as somebody has it, and with it what it began with** (`Arc`): `alone` in `Step.ends` and `Step.thaws`.
* That a thread which has a number sees what's written there: as before, by the index's lock.

What a session finds there costs it no heartbeats, and what it reads itself costs none, either (`OffTheCount` in `Loader::load_from` and in its `value`): so its count goes by neither.

| here | in the code | as read |
|---|---|---|
| `Next.read` | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Next::read` | `b853362f` |
| `Reader.Step.reads`, `publishes`, `leaves`: and that nothing is read of a map that may be gone | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Terms::reads` | `5f760242` |
| that one at a time does; `Reader.Step.stops` | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Terms::reads_on` | `c5c0711f` |
| `Reader.Step.handsIn` | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Terms::asks_for` | `ac1c9751` |
| `Reader.Comes.start`: of the import's own map | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Terms::begin` | `12018ac7` |
| `Reader.Step.begins` | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Terms::newest` | `31f6a9d1` |
| a version, and the store that goes on from it | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Next::freeze` | `413b3db2` |
| who begins with it: a store for the constants of this map | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Known::of` | `5a468df9` |
| the same: with another map it begins anew | `ports/slean-kernel-lean/src/nbe_bridge.rs` `adopt_imports` | `e5c43bba` |
| `gets`: whether a constant is there | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Known::has_read` | `a8da0232` |
| `alone`: what it states | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Loader::read_in` | `c9cecb1e` |
| the same: its value | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Loader::read_value` | `13a12349` |
| what's handed in: names | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Known::keep_loaded` | `9a39b009` |
| `Store.on`, `Stores.Step.begins`; and that the one it begins with finds its own terms (`Right.finds`) | `engines/slean-term/src/store.rs` `Data::on` | `f7d3cc76` |
| the same: for one of many | `engines/slean-term/src/store.rs` `Store::on` | `6b56206d` |
| the same: for whoever goes on | `engines/slean-term/src/store.rs` `Store::going_on` | `e20f3088` |
| the same: the index that's copied | `engines/slean-term/src/store.rs` `copied` | `69a76bb2` |
| the same: the chunks | `engines/slean-term/src/chunked.rs` `Chunked::begins_with` | `3cf08ca7` |
| `behind` | `engines/slean-term/src/chunked.rs` `Chunked::behind` | `c02126dc` |
| `Stores.Step.interns`: `Store.find`, and a number that's nobody's | `engines/slean-term/src/store.rs` `Store::intern` | `7b3d7ac0` |
| the same: a term | `engines/slean-term/src/store.rs` `Builder::intern_expr` | `907db805` |
| `Store.find`: in a frozen store | `engines/slean-term/src/store.rs` `Frozen::find` | `55d33a51` |
| the same: a term | `engines/slean-term/src/store.rs` `Frozen::find_expr` | `f2c468b9` |
| `Stores.Step.freezes` | `engines/slean-term/src/store.rs` `Store::freeze` | `ee9746c3` |
| `Stores.Step.thaws` | `engines/slean-term/src/store.rs` `Frozen::thaw` | `45e0736c` |
| `Stores.Step.ends`: what the entries of its own chunks have | `engines/slean-term/src/store.rs` `Data::drop` | `5b9bab7b` |
| the same: those chunks | `engines/slean-term/src/chunked.rs` `Chunked::drop` | `63496cf4` |
-/

set_option linter.unusedSectionVars false

namespace ConstantsReadOnce

/-- `f`, but `b` at `a`. -/
def put {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

attribute [local grind =] put

/-! ## Stores that begin with another one's terms -/

namespace Stores

/-- A store. Its nodes lie in chunks, each of which stays where it is. -/
structure Store (Node : Type) where
  /-- Where each of its chunks lies, by the chunk's number. -/
  chunk : Nat → Option Nat := fun _ => none
  /-- So many of them, the first ones, are others'. -/
  others : Nat := 0
  /-- Those that it began with: a version, and what that one began with. -/
  began : List Nat := []
  /-- The index that it asks first, the version's, and its own. -/
  first : Node → Option Nat := fun _ => none
  index : Node → Option Nat := fun _ => none
  /-- All numbers that were gave are below this. -/
  len : Nat := 0
  /-- Nobody writes there any more. -/
  frozen : Bool := false

/-- What lies in the memory that the system gave, of which there are so many pieces; and all stores. -/
structure World (Node : Type) where
  mem : Nat → Nat → Option Node := fun _ _ => none
  gave : Nat := 0
  store : Nat → Option (Store Node) := fun _ => none

section
variable {Node : Type} [DecidableEq Node] (C : Nat)

/-- The first number of the first chunk that has none of the first `len`. (`C` nodes are a chunk.) -/
def behind (len : Nat) : Nat := (len + (C - 1)) / C * C

/-- What the store `s` has at the number `i`. -/
def World.node (w : World Node) (s : Store Node) (i : Nat) : Option Node := (s.chunk (i / C)).bind fun a => w.mem a (i % C)

/-- By what number a node is found. -/
def Store.find (s : Store Node) (k : Node) : Option Nat := (s.first k).or (s.index k)

/-- One that begins with the terms of `sv`, the store `v`: for one of many, or for whoever goes on, with a copy of its index. Its own numbers begin with a chunk of its own. -/
def Store.on (v : Nat) (sv : Store Node) (goesOn : Bool) : Store Node where
  chunk c := if c < behind C sv.len / C then sv.chunk c else none
  others := behind C sv.len / C
  began := v :: sv.began
  first := if goesOn then fun _ => none else sv.index
  index := if goesOn then sv.index else fun _ => none
  len := behind C sv.len

/-- `s` with the node `k` at the number `i`. -/
def Store.with (s : Store Node) (k : Node) (i : Nat) : Store Node := { s with index := put s.index k (some i), len := max s.len (i + 1) }

/-- What any thread does with any store. -/
inductive Step : World Node → World Node → Prop
  /-- An empty one. -/
  | makes {w} (t : Nat) (new : w.store t = none) : Step w { w with store := put w.store t (some {}) }
  /-- One that begins with the terms of `v`, a frozen one with one index. -/
  | begins {w} (t v : Nat) (sv : Store Node) (goesOn : Bool) (new : w.store t = none) (there : w.store v = some sv) (f : sv.frozen = true)
      (one : ∀ k, sv.first k = none) : Step w { w with store := put w.store t (some (Store.on C v sv goesOn)) }
  /-- A chunk more for numbers of its own, with nothing in it. -/
  | grows {w} (t c : Nat) (s : Store Node) (there : w.store t = some s) (live : s.frozen = false) (free : s.chunk c = none) (own : s.others ≤ c) :
      Step w { mem := put w.mem w.gave fun _ => none, gave := w.gave + 1, store := put w.store t (some { s with chunk := put s.chunk c (some w.gave) }) }
  /-- A node that isn't found gets a number that nobody has. -/
  | interns {w} (t i a : Nat) (k : Node) (s : Store Node) (there : w.store t = some s) (live : s.frozen = false) (isnt : s.find k = none)
      (own : s.others ≤ i / C) (free : w.node C s i = none) (its : s.chunk (i / C) = some a) :
      Step w { w with mem := put w.mem a (put (w.mem a) (i % C) (some k)), store := put w.store t (some (s.with k i)) }
  | freezes {w} (t : Nat) (s : Store Node) (there : w.store t = some s) : Step w { w with store := put w.store t (some { s with frozen := true }) }
  /-- It's written on where nobody began with it. -/
  | thaws {w} (t : Nat) (s : Store Node) (there : w.store t = some s) (alone : ∀ u su, w.store u = some su → t ∉ su.began) :
      Step w { w with store := put w.store t (some { s with frozen := false }) }
  /-- It goes, once nobody lives who began with it. In the chunks that it gives back can be anything from then on. -/
  | ends {w} (t : Nat) (s : Store Node) (mem : Nat → Nat → Option Node) (there : w.store t = some s)
      (alone : ∀ u su, w.store u = some su → t ∉ su.began) (same : ∀ a, (∀ c, s.others ≤ c → s.chunk c ≠ some a) → mem a = w.mem a) :
      Step w { w with mem := mem, store := put w.store t none }

inductive Comes : World Node → Prop
  | start : Comes {}
  | step {w w'} : Comes w → Step C w w' → Comes w'

/-- What's so at each moment. -/
structure Right (w : World Node) : Prop where
  /-- A chunk is one store's own, and one of its. -/
  apart : ∀ t t' s s' c c' a, w.store t = some s → w.store t' = some s' → s.others ≤ c → s'.others ≤ c' → s.chunk c = some a → s'.chunk c' = some a → t = t' ∧ c = c'
  known : ∀ t s c a, w.store t = some s → s.chunk c = some a → a < w.gave
  /-- One that isn't its own is that of one that it began with. -/
  theirs : ∀ t s c a, w.store t = some s → s.chunk c = some a → c < s.others →
    ∃ v sv, v ∈ s.began ∧ w.store v = some sv ∧ sv.others ≤ c ∧ sv.chunk c = some a
  /-- Those are there still, as they were. -/
  stand : ∀ t s v, w.store t = some s → v ∈ s.began → ∃ sv, w.store v = some sv ∧ sv.frozen = true
  finds : ∀ t s k i, w.store t = some s → (s.find k = some i ↔ w.node C s i = some k)
  below : ∀ t s k i, w.store t = some s → w.node C s i = some k → i < s.len

section
theorem at_least (hC : 0 < C) (len : Nat) : len ≤ behind C len := by
  have a := Nat.div_add_mod (len + (C - 1)) C
  have b := Nat.mod_lt (len + (C - 1)) hC
  rw [Nat.mul_comm] at a
  unfold behind
  omega

theorem in_the_first (hC : 0 < C) {i len : Nat} (h : i < len) : i / C < behind C len / C := by
  have := at_least C hC len
  have e : behind C len / C * C = behind C len := by unfold behind; rw [Nat.mul_div_cancel _ hC]
  exact (Nat.div_lt_iff_lt_mul hC).2 (by omega)

/-- Two numbers of one chunk have two places there. -/
theorem another_place {i j : Nat} (h : i ≠ j) (c : i / C = j / C) : i % C ≠ j % C := by
  intro m
  apply h
  rw [← Nat.div_add_mod i C, ← Nat.div_add_mod j C, c, m]

theorem node_same {w w' : World Node} {s : Store Node} (h : ∀ c a, s.chunk c = some a → w'.mem a = w.mem a) (i : Nat) : w'.node C s i = w.node C s i := by
  unfold World.node
  cases e : s.chunk (i / C) with
  | none => rfl
  | some a => simp [h _ _ e]

/-- Whose a chunk is: the store's own, or that of a frozen one that it began with. -/
theorem owner {w : World Node} (h : Right C w) {u c a : Nat} {su : Store Node} (hu : w.store u = some su) (e : su.chunk c = some a) :
    ∃ v sv, w.store v = some sv ∧ sv.others ≤ c ∧ sv.chunk c = some a ∧ (v = u ∨ v ∈ su.began ∧ sv.frozen = true) := by
  by_cases l : su.others ≤ c
  · exact ⟨u, su, hu, l, e, .inl rfl⟩
  · obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u su c a hu e (by omega)
    obtain ⟨sv', hv', f⟩ := h.stand u su v hu m
    rw [hv] at hv'; cases hv'
    exact ⟨v, sv, hv, o, e', .inr ⟨m, f⟩⟩

/-- What a store that's written on has for its own is no other one's, and at no other place of its. -/
theorem elsewhere {w : World Node} (h : Right C w) {t c a : Nat} {s : Store Node} (ht : w.store t = some s) (live : s.frozen = false) (own : s.others ≤ c)
    (e : s.chunk c = some a) {u c' : Nat} {su : Store Node} (hu : w.store u = some su) (e' : su.chunk c' = some a) : u = t ∧ c' = c := by
  obtain ⟨v, sv, hv, o, e'', r⟩ := owner C h hu e'
  obtain ⟨r1, r2⟩ := h.apart v t sv s c' c a hv ht o own e'' e
  subst r1
  rcases r with r | ⟨_, f⟩
  · exact ⟨r.symm, r2⟩
  · rw [hv] at ht; cases ht; rw [f] at live; cases live

/-- Nor is it one's who didn't begin with it. -/
theorem not_theirs {w : World Node} (h : Right C w) {t : Nat} {s : Store Node} (ht : w.store t = some s) {u c a : Nat} {su : Store Node} (hu : w.store u = some su)
    (ne : u ≠ t) (alone : t ∉ su.began) (e : su.chunk c = some a) : ∀ c', s.others ≤ c' → s.chunk c' ≠ some a := by
  intro c' own e'
  obtain ⟨v, sv, hv, o, e'', r⟩ := owner C h hu e
  obtain ⟨r1, _⟩ := h.apart v t sv s c c' a hv ht o own e'' e'
  subst r1
  rcases r with r | ⟨m, _⟩
  · exact ne r.symm
  · exact alone m

/-- One that begins with another one's terms has at each number what that has, and nothing at any other. -/
theorem node_on {w : World Node} (v : Nat) {sv : Store Node} (goesOn : Bool) (hC : 0 < C) (b : ∀ i k, w.node C sv i = some k → i < sv.len) (mem : Nat → Nat → Option Node)
    (m : ∀ c a, sv.chunk c = some a → mem a = w.mem a) (i : Nat) (w' : World Node) (hw : w'.mem = mem) :
    w'.node C (Store.on C v sv goesOn) i = w.node C sv i := by
  unfold World.node Store.on
  by_cases l : i / C < behind C sv.len / C
  · simp only [l, ite_true]
    cases e : sv.chunk (i / C) with
    | none => rfl
    | some a => simp [hw, m _ _ e]
  · simp only [l, ite_false, Option.bind_none]
    cases e : w.node C sv i with
    | none => unfold World.node at e; exact e.symm
    | some k => exact absurd (in_the_first C hC (b i k e)) l
end

/-- Nothing else changes where nobody writes any more, or somebody does again who's alone with it. -/
theorem turned {w : World Node} (h : Right C w) {t : Nat} {s : Store Node} (there : w.store t = some s) (f : Bool)
    (ok : ∀ u su, w.store u = some su → f = true ∨ t ∉ su.began) : Right C { w with store := put w.store t (some { s with frozen := f }) } := by
  have same : ∀ u su, put w.store t (some { s with frozen := f }) u = some su → ∃ so, w.store u = some so ∧ so.chunk = su.chunk ∧ so.others = su.others ∧ so.began = su.began ∧
      so.find = su.find ∧ so.len = su.len := by
    intro u su hu
    by_cases e : u = t
    · subst e; simp [put] at hu; subst hu; exact ⟨s, there, rfl, rfl, rfl, rfl, rfl⟩
    · simp [put, e] at hu; exact ⟨su, hu, rfl, rfl, rfl, rfl, rfl⟩
  have node : ∀ su so i, so.chunk = su.chunk → World.node C { w with store := put w.store t (some { s with frozen := f }) } su i = w.node C so i := by
    intro su so i e; unfold World.node; rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u u' su su' c c' b hu hu' o o' e e'
    obtain ⟨so, hso, r1, r2, _⟩ := same u su hu
    obtain ⟨so', hso', r1', r2', _⟩ := same u' su' hu'
    exact h.apart u u' so so' c c' b hso hso' (r2 ▸ o) (r2' ▸ o') (r1 ▸ e) (r1' ▸ e')
  · intro u su c b hu e
    obtain ⟨so, hso, r1, _⟩ := same u su hu
    exact h.known u so c b hso (r1 ▸ e)
  · intro u su c b hu e l
    obtain ⟨so, hso, r1, r2, r3, _⟩ := same u su hu
    obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u so c b hso (r1 ▸ e) (r2 ▸ l)
    by_cases x : v = t
    · subst x; rw [there] at hv; cases hv
      exact ⟨v, { s with frozen := f }, r3 ▸ m, by simp [put], o, e'⟩
    · exact ⟨v, sv, r3 ▸ m, by simp [put, x, hv], o, e'⟩
  · intro u su v hu m
    obtain ⟨so, hso, _, _, r3, _⟩ := same u su hu
    obtain ⟨sv, hv, fz⟩ := h.stand u so v hso (r3 ▸ m)
    by_cases x : v = t
    · subst x
      rcases ok u so hso with r | r
      · exact ⟨{ s with frozen := f }, by simp [put], r⟩
      · exact absurd (r3 ▸ m) r
    · exact ⟨sv, by simp [put, x, hv], fz⟩
  · intro u su k i hu
    obtain ⟨so, hso, r1, _, _, r4, _⟩ := same u su hu
    rw [node su so i r1, ← r4]; exact h.finds u so k i hso
  · intro u su k i hu
    obtain ⟨so, hso, r1, _, _, _, r5⟩ := same u su hu
    rw [node su so i r1, ← r5]; exact h.below u so k i hso

theorem right_step (hC : 0 < C) {w w' : World Node} (h : Right C w) (st : Step C w w') : Right C w' := by
  cases st with
  | makes t new =>
    have no : ∀ u s v, w.store u = some s → v ∈ s.began → v ≠ t := by
      intro u s v hu m e; subst e
      obtain ⟨sv, hv, _⟩ := h.stand u s v hu m
      rw [new] at hv; cases hv
    have cases_ : ∀ u s, put w.store t (some {}) u = some s → (u = t ∧ s = {}) ∨ (u ≠ t ∧ w.store u = some s) := by
      intro u s hu; by_cases e : u = t <;> simp [put, e] at hu ⊢
      · exact hu.symm
      · exact hu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u u' s s' c c' a hu hu' o o' e e'
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · cases e
      rcases cases_ u' s' hu' with ⟨_, rfl⟩ | ⟨_, hu'⟩
      · cases e'
      exact h.apart u u' s s' c c' a hu hu' o o' e e'
    · intro u s c a hu e
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · cases e
      · exact h.known u s c a hu e
    · intro u s c a hu e l
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · cases e
      · obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u s c a hu e l
        exact ⟨v, sv, m, by simp [put, no u s v hu m, hv], o, e'⟩
    · intro u s v hu m
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · cases m
      · obtain ⟨sv, hv, f⟩ := h.stand u s v hu m
        exact ⟨sv, by simp [put, no u s v hu m, hv], f⟩
    · intro u s k i hu
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · simp [Store.find, World.node]
      · exact h.finds u s k i hu
    · intro u s k i hu e
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · simp [World.node] at e
      · exact h.below u s k i hu e
  | begins t v sv goesOn new there f one =>
    have no : ∀ u s v, w.store u = some s → v ∈ s.began → v ≠ t := by
      intro u s v hu m e; subst e
      obtain ⟨sv, hv, _⟩ := h.stand u s v hu m
      rw [new] at hv; cases hv
    have vt : v ≠ t := by intro e; subst e; rw [new] at there; cases there
    have cases_ : ∀ u s, put w.store t (some (Store.on C v sv goesOn)) u = some s → (u = t ∧ s = Store.on C v sv goesOn) ∨ (u ≠ t ∧ w.store u = some s) := by
      intro u s hu; by_cases e : u = t <;> simp [put, e] at hu ⊢
      · exact hu.symm
      · exact hu
    have its : ∀ c a, (Store.on C v sv goesOn).chunk c = some a → c < behind C sv.len / C ∧ sv.chunk c = some a := by
      intro c a e; simp only [Store.on] at e
      by_cases l : c < behind C sv.len / C <;> simp [l] at e ⊢; exact e
    have node := fun i => node_on C v goesOn hC (fun i k => h.below v sv k i there) w.mem (fun _ _ _ => rfl) i
      ({ w with store := put w.store t (some (Store.on C v sv goesOn)) }) rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u u' s s' c c' a hu hu' o o' e e'
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · have := (its c a e).1; simp only [Store.on] at o; omega
      rcases cases_ u' s' hu' with ⟨_, rfl⟩ | ⟨_, hu'⟩
      · have := (its c' a e').1; simp only [Store.on] at o'; omega
      exact h.apart u u' s s' c c' a hu hu' o o' e e'
    · intro u s c a hu e
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · exact h.known v sv c a there (its c a e).2
      · exact h.known u s c a hu e
    · intro u s c a hu e l
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · obtain ⟨x, sx, hx, o, e', r⟩ := owner C h there (its c a e).2
        have xt : x ≠ t := by intro e; subst e; rw [new] at hx; cases hx
        refine ⟨x, sx, ?_, by simp [put, xt, hx], o, e'⟩
        rcases r with rfl | ⟨m, _⟩ <;> simp [Store.on, *]
      · obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u s c a hu e l
        exact ⟨v, sv, m, by simp [put, no u s v hu m, hv], o, e'⟩
    · intro u s x hu m
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · simp only [Store.on, List.mem_cons] at m
        rcases m with rfl | m
        · exact ⟨sv, by simp [put, vt, there], f⟩
        · obtain ⟨sx, hx, f⟩ := h.stand v sv x there m
          exact ⟨sx, by simp [put, no v sv x there m, hx], f⟩
      · obtain ⟨sx, hx, f⟩ := h.stand u s x hu m
        exact ⟨sx, by simp [put, no u s x hu m, hx], f⟩
    · intro u s k i hu
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · rw [node i, ← h.finds v sv k i there]
        unfold Store.find Store.on
        cases goesOn <;> simp [one k]
      · exact h.finds u s k i hu
    · intro u s k i hu e
      rcases cases_ u s hu with ⟨_, rfl⟩ | ⟨_, hu⟩
      · rw [node i] at e
        have := h.below v sv k i there e
        have := at_least C hC sv.len
        simp only [Store.on]; omega
      · exact h.below u s k i hu e
  | grows t c s there live free own =>
    have old : ∀ u su c' a, w.store u = some su → su.chunk c' = some a → a ≠ w.gave := by
      intro u su c' a hu e; have := h.known u su c' a hu e; omega
    have cases_ : ∀ u su, put w.store t (some { s with chunk := put s.chunk c (some w.gave) }) u = some su →
        (u = t ∧ su = { s with chunk := put s.chunk c (some w.gave) }) ∨ (u ≠ t ∧ w.store u = some su) := by
      intro u s hu; by_cases e : u = t <;> simp [put, e] at hu ⊢
      · exact hu.symm
      · exact hu
    -- each chunk is one that was there, or the new one, which is this store's alone
    have chunk : ∀ u su c' a, put w.store t (some { s with chunk := put s.chunk c (some w.gave) }) u = some su → su.chunk c' = some a →
        (u = t ∧ c' = c ∧ a = w.gave) ∨ ∃ so, w.store u = some so ∧ so.chunk c' = some a ∧ so.others = su.others := by
      intro u su c' a hu e
      rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
      · by_cases l : c' = c
        · simp [put, l] at e; exact .inl ⟨rfl, l, e.symm⟩
        · simp [put, l] at e; exact .inr ⟨s, there, e, rfl⟩
      · exact .inr ⟨su, hu, e, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u u' su su' c1 c2 a hu hu' o o' e e'
      rcases chunk u su c1 a hu e with ⟨rfl, rfl, rfl⟩ | ⟨so, hso, eo, oo⟩
      · rcases chunk u' su' c2 _ hu' e' with ⟨rfl, rfl, _⟩ | ⟨so', hso', eo', _⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd rfl (old _ _ _ _ hso' eo')
      · rcases chunk u' su' c2 a hu' e' with ⟨rfl, rfl, rfl⟩ | ⟨so', hso', eo', oo'⟩
        · exact absurd rfl (old _ _ _ _ hso eo)
        · exact h.apart u u' so so' c1 c2 a hso hso' (by omega) (by omega) eo eo'
    · intro u su c' a hu e
      rcases chunk u su c' a hu e with ⟨rfl, rfl, rfl⟩ | ⟨so, hso, eo, _⟩
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.known u so c' a hso eo)
    · intro u su c' a hu e l
      rcases chunk u su c' a hu e with ⟨rfl, rfl, rfl⟩ | ⟨so, hso, eo, oo⟩
      · rcases cases_ u su hu with ⟨_, rfl⟩ | ⟨ne, _⟩
        · simp at l; omega
        · exact absurd rfl ne
      · obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u so c' a hso eo (by omega)
        have m' : v ∈ su.began := by
          rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
          · rw [there] at hso; cases hso; exact m
          · rw [hu] at hso; cases hso; exact m
        obtain ⟨sv', hv', f⟩ := h.stand u so v hso m
        have vt : v ≠ t := by intro e; subst e; rw [there] at hv'; cases hv'; rw [f] at live; cases live
        exact ⟨v, sv, m', by simp [put, vt, hv], o, e'⟩
    · intro u su v hu m
      have : ∃ so, w.store u = some so ∧ v ∈ so.began := by
        rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
        · exact ⟨s, there, m⟩
        · exact ⟨su, hu, m⟩
      obtain ⟨so, hso, m⟩ := this
      obtain ⟨sv, hv, f⟩ := h.stand u so v hso m
      have vt : v ≠ t := by intro e; subst e; rw [there] at hv; cases hv; rw [f] at live; cases live
      exact ⟨sv, by simp [put, vt, hv], f⟩
    all_goals
      intro u su k i hu
      have : ∃ so, w.store u = some so ∧ so.find k = su.find k ∧ so.len = su.len ∧
          World.node C { mem := put w.mem w.gave fun _ => none, gave := w.gave + 1, store := put w.store t (some { s with chunk := put s.chunk c (some w.gave) }) } su i = w.node C so i := by
        rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
        · refine ⟨s, there, rfl, rfl, ?_⟩
          unfold World.node
          by_cases l : i / C = c
          · simp [put, l, free]
          · simp only [put, l, ite_false]
            cases e : s.chunk (i / C) with
            | none => rfl
            | some a => simp [old _ _ _ _ there e]
        · refine ⟨su, hu, rfl, rfl, node_same C (fun c a e => ?_) i⟩
          simp [put, old _ _ _ _ hu e]
      obtain ⟨so, hso, e1, e2, e3⟩ := this
      rw [e3]
    · rw [← e1]; exact h.finds u so k i hso
    · rw [← e2]; exact h.below u so k i hso
  | interns t i a k s there live isnt own free its =>
    have cases_ : ∀ u su, put w.store t (some (s.with k i)) u = some su → (u = t ∧ su = s.with k i) ∨ (u ≠ t ∧ w.store u = some su) := by
      intro u s hu; by_cases e : u = t <;> simp [put, e] at hu ⊢
      · exact hu.symm
      · exact hu
    -- each store has the chunks that it had, and began with the same
    have same : ∀ u su, put w.store t (some (s.with k i)) u = some su → ∃ so, w.store u = some so ∧ so.chunk = su.chunk ∧ so.others = su.others ∧ so.began = su.began ∧
        so.frozen = su.frozen := by
      intro u su hu
      rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
      · exact ⟨s, there, rfl, rfl, rfl, rfl⟩
      · exact ⟨su, hu, rfl, rfl, rfl, rfl⟩
    have back : ∀ v sv, w.store v = some sv → ∃ sn, put w.store t (some (s.with k i)) v = some sn ∧ sv.chunk = sn.chunk ∧ sv.others = sn.others ∧ sv.frozen = sn.frozen := by
      intro v sv hv
      by_cases e : v = t
      · subst e; rw [there] at hv; cases hv
        exact ⟨s.with k i, by simp [put], rfl, rfl, rfl⟩
      · exact ⟨sv, by simp [put, e, hv], rfl, rfl, rfl⟩
    -- what's at a number of any store is as it was, but at this one
    have node : ∀ u so j, w.store u = some so → World.node C { w with mem := put w.mem a (put (w.mem a) (i % C) (some k)) } so j =
        if u = t ∧ j = i then some k else w.node C so j := by
      intro u so j hu
      unfold World.node
      cases e : so.chunk (j / C) with
      | none =>
        by_cases l : u = t ∧ j = i
        · obtain ⟨rfl, rfl⟩ := l
          rw [there] at hu; cases hu; rw [its] at e; cases e
        · simp [l]
      | some b =>
        by_cases l : b = a
        · subst l
          obtain ⟨rfl, r⟩ := elsewhere C h there live own its hu e
          by_cases m : j = i
          · subst m; simp [put]
          · simp [put, m, another_place C m r]
        · have : ¬ (u = t ∧ j = i) := by
            rintro ⟨rfl, rfl⟩; rw [there] at hu; cases hu; rw [its] at e; cases e; exact l rfl
          simp [put, l, this]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u u' su su' c c' b hu hu' o o' e e'
      obtain ⟨so, hso, r1, r2, _, _⟩ := same u su hu
      obtain ⟨so', hso', r1', r2', _, _⟩ := same u' su' hu'
      exact h.apart u u' so so' c c' b hso hso' (r2 ▸ o) (r2' ▸ o') (r1 ▸ e) (r1' ▸ e')
    · intro u su c b hu e
      obtain ⟨so, hso, r1, _, _, _⟩ := same u su hu
      exact h.known u so c b hso (r1 ▸ e)
    · intro u su c b hu e l
      obtain ⟨so, hso, r1, r2, r3, _⟩ := same u su hu
      obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u so c b hso (r1 ▸ e) (r2 ▸ l)
      obtain ⟨sn, hn, r4, r5, _⟩ := back v sv hv
      exact ⟨v, sn, r3 ▸ m, hn, r5 ▸ o, r4 ▸ e'⟩
    · intro u su v hu m
      obtain ⟨so, hso, _, _, r3, _⟩ := same u su hu
      obtain ⟨sv, hv, f⟩ := h.stand u so v hso (r3 ▸ m)
      obtain ⟨sn, hn, _, _, r6⟩ := back v sv hv
      exact ⟨sn, hn, r6 ▸ f⟩
    · intro u su k' j hu
      rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨ne, hu⟩
      · have e := node u s j there
        change _ ↔ World.node C { w with mem := put w.mem a (put (w.mem a) (i % C) (some k)) } s j = some k'
        rw [e]
        have f := h.finds u s k' j there
        have fk := h.finds u s k j there
        unfold Store.find Store.with at *
        by_cases l : j = i
        · subst l
          by_cases m : k' = k
          · subst m; simp [put]
            cases n : s.first k' with
            | none => simp
            | some x => simp [n] at isnt
          · rw [free] at f
            have e' : put s.index k (some j) k' = s.index k' := by simp [put, m]
            simp only [e']
            constructor
            · intro r; exact absurd (f.1 r) (by simp)
            · intro r; simp at r; exact absurd r.symm m
        · simp [l]
          by_cases m : k' = k
          · subst m
            rw [← fk, isnt]
            simp [put]
            cases n : s.first k' with
            | none => simp; exact fun r => l r.symm
            | some x => simp [n] at isnt
          · simpa [put, m] using f
      · have e := node u su j hu
        change _ ↔ World.node C { w with mem := put w.mem a (put (w.mem a) (i % C) (some k)) } su j = some k'
        rw [e]; simp [ne]
        exact h.finds u su k' j hu
    · intro u su k' j hu e'
      rcases cases_ u su hu with ⟨rfl, rfl⟩ | ⟨ne, hu⟩
      · have e := node u s j there
        change World.node C { w with mem := put w.mem a (put (w.mem a) (i % C) (some k)) } s j = some k' at e'
        rw [e] at e'
        show j < max s.len (i + 1)
        by_cases l : j = i
        · omega
        · simp [l] at e'
          have := h.below u s k' j there e'; omega
      · have e := node u su j hu
        change World.node C { w with mem := put w.mem a (put (w.mem a) (i % C) (some k)) } su j = some k' at e'
        rw [e] at e'; simp [ne] at e'
        exact h.below u su k' j hu e'
  | freezes t s there =>
    exact turned C h there true fun _ _ _ => .inl rfl
  | thaws t s there alone =>
    exact turned C h there false fun u su hu => .inr (alone u su hu)
  | ends t s mem there alone same =>
    have old : ∀ u su, put w.store t none u = some su → u ≠ t ∧ w.store u = some su := by
      intro u su hu; by_cases e : u = t <;> simp [put, e] at hu ⊢; exact hu
    have lives : ∀ u su v, w.store u = some su → v ∈ su.began → v ≠ t := by
      intro u su v hu m e; subst e; exact alone u su hu m
    have node : ∀ u su i, u ≠ t → w.store u = some su → World.node C { w with mem := mem, store := put w.store t none } su i = w.node C su i := by
      intro u su i ne hu
      exact node_same C (fun c a e => same a (not_theirs C h there hu ne (alone u su hu) e)) i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u u' su su' c c' a hu hu'
      exact h.apart u u' su su' c c' a (old u su hu).2 (old u' su' hu').2
    · intro u su c a hu; exact h.known u su c a (old u su hu).2
    · intro u su c a hu e l
      obtain ⟨v, sv, m, hv, o, e'⟩ := h.theirs u su c a (old u su hu).2 e l
      exact ⟨v, sv, m, by simp [put, lives u su v (old u su hu).2 m, hv], o, e'⟩
    · intro u su v hu m
      obtain ⟨sv, hv, f⟩ := h.stand u su v (old u su hu).2 m
      exact ⟨sv, by simp [put, lives u su v (old u su hu).2 m, hv], f⟩
    · intro u su k i hu
      rw [node u su i (old u su hu).1 (old u su hu).2]; exact h.finds u su k i (old u su hu).2
    · intro u su k i hu
      rw [node u su i (old u su hu).1 (old u su hu).2]; exact h.below u su k i (old u su hu).2

/-- That's so at each moment. -/
theorem right (hC : 0 < C) {w : World Node} (h : Comes C w) : Right C w := by
  induction h with
  | start => constructor <;> simp
  | step _ st h => exact right_step C hC h st

/-- **Theorem.** A term has one number in a store: whichever two numbers have the same node are one. -/
theorem one_number_for_a_term (hC : 0 < C) {w : World Node} (h : Comes C w) {t : Nat} {s : Store Node} (ht : w.store t = some s) {i j : Nat} {k : Node}
    (a : w.node C s i = some k) (b : w.node C s j = some k) : i = j := by
  have a := ((right C hC h).finds t s k i ht).2 a
  have b := ((right C hC h).finds t s k j ht).2 b
  rw [a] at b; exact Option.some.inj b

/-- **Theorem.** What's found is there, and what's there is found. -/
theorem found_is_there (hC : 0 < C) {w : World Node} (h : Comes C w) {t : Nat} {s : Store Node} (ht : w.store t = some s) (k : Node) (i : Nat) :
    s.find k = some i ↔ w.node C s i = some k := (right C hC h).finds t s k i ht

/-- **Theorem.** A store that begins with a version has at each number what that has. -/
theorem it_begins_with_the_same (hC : 0 < C) {w : World Node} (h : Comes C w) {t v : Nat} {sv : Store Node} (goesOn : Bool) (there : w.store v = some sv) (i : Nat) :
    World.node C { w with store := put w.store t (some (Store.on C v sv goesOn)) } (Store.on C v sv goesOn) i = w.node C sv i :=
  node_on C v goesOn hC (fun i k => (right C hC h).below v sv k i there) w.mem (fun _ _ _ => rfl) i _ rfl

/-- **Theorem.** What a store has at a number it has there for as long as it lives, whatever anybody does. -/
theorem what_is_there_stays (hC : 0 < C) {w w' : World Node} (c : Comes C w) (st : Step C w w') {u : Nat} {su su' : Store Node} (hu : w.store u = some su)
    (hu' : w'.store u = some su') {i : Nat} {k : Node} (e : w.node C su i = some k) : w'.node C su' i = some k := by
  have h := right C hC c
  -- where one that wasn't there comes, it's another one
  have others : ∀ t x, w.store t = none → put w.store t (some x) u = some su' → su' = su := by
    intro t x new hp
    have ne : u ≠ t := by intro r; subst r; rw [new] at hu; cases hu
    simp only [put, ne, ite_false, hu, Option.some.injEq] at hp; exact hp.symm
  cases st with
  | makes t new => rw [others t _ new hu']; exact e
  | begins t v sv goesOn new => rw [others t _ new hu']; exact e
  | grows t c s there live free own =>
    unfold World.node at e ⊢
    cases d : su.chunk (i / C) with
    | none => rw [d] at e; cases e
    | some a =>
      have old := h.known u su _ a hu d
      have d' : su'.chunk (i / C) = some a := by
        by_cases r : u = t
        · subst r; rw [there] at hu; cases hu
          simp [put] at hu'; subst hu'
          have : i / C ≠ c := by intro l; rw [l, free] at d; cases d
          simp [put, this, d]
        · simp [put, r, hu] at hu'; subst hu'; exact d
      rw [d] at e; rw [d']
      have : a ≠ w.gave := by omega
      simpa [put, this] using e
  | interns t j a k' s there live isnt own free its =>
    have ch : su'.chunk = su.chunk := by
      by_cases r : u = t
      · subst r; rw [there] at hu; cases hu
        simp [put] at hu'; subst hu'; rfl
      · simp [put, r, hu] at hu'; subst hu'; rfl
    unfold World.node at e ⊢
    rw [ch]
    cases d : su.chunk (i / C) with
    | none => rw [d] at e; cases e
    | some b =>
      rw [d] at e
      by_cases l : b = a
      · subst l
        obtain ⟨rfl, r⟩ := elsewhere C h there live own its hu d
        rw [there] at hu; cases hu
        have ne : i ≠ j := by
          intro m; subst m; unfold World.node at free; rw [d] at free; rw [free] at e; cases e
        simpa [put, another_place C ne r] using e
      · simpa [put, l] using e
  | freezes t s there =>
    by_cases r : u = t
    · subst r; rw [there] at hu; cases hu; simp [put] at hu'; subst hu'; exact e
    · simp [put, r, hu] at hu'; subst hu'; exact e
  | thaws t s there alone =>
    by_cases r : u = t
    · subst r; rw [there] at hu; cases hu; simp [put] at hu'; subst hu'; exact e
    · simp [put, r, hu] at hu'; subst hu'; exact e
  | ends t s mem there alone same =>
    by_cases r : u = t
    · subst r; simp [put] at hu'
    · simp [put, r, hu] at hu'; subst hu'
      rw [← e]; exact node_same C (fun c a e => same a (not_theirs C h there hu r (alone u su hu) e)) i

/-! ### Terms -/

/-- A term, a level, a name: what's in its node itself, and its parts. -/
inductive Tree (Own : Type) where
  | node (own : Own) (parts : List (Tree Own))

variable {Own : Type} [DecidableEq Own]

mutual
/-- The number `i` of the store `s` stands for the term `t`: its node has what `t`'s has, and the numbers there stand for its parts. -/
def Stands (w : World (Own × List Nat)) (s : Store (Own × List Nat)) (i : Nat) : Tree Own → Prop
  | .node own parts => ∃ numbers, w.node C s i = some (own, numbers) ∧ StandAll w s numbers parts
def StandAll (w : World (Own × List Nat)) (s : Store (Own × List Nat)) : List Nat → List (Tree Own) → Prop
  | [], [] => True
  | i :: is, t :: ts => Stands w s i t ∧ StandAll w s is ts
  | _, _ => False
end

mutual
theorem same_number (hC : 0 < C) {w : World (Own × List Nat)} (h : Comes C w) {u : Nat} {s : Store (Own × List Nat)} (hs : w.store u = some s) :
    ∀ (t : Tree Own) (i j : Nat), Stands C w s i t → Stands C w s j t → i = j
  | .node own parts, i, j, a, b => by
    unfold Stands at a b
    obtain ⟨is, ei, ai⟩ := a
    obtain ⟨js, ej, aj⟩ := b
    have := same_numbers hC h hs parts is js ai aj
    subst this
    exact one_number_for_a_term C hC h hs ei ej
theorem same_numbers (hC : 0 < C) {w : World (Own × List Nat)} (h : Comes C w) {u : Nat} {s : Store (Own × List Nat)} (hs : w.store u = some s) :
    ∀ (ts : List (Tree Own)) (is js : List Nat), StandAll C w s is ts → StandAll C w s js ts → is = js
  | [], is, js, a, b => by
    cases is <;> cases js <;> simp [StandAll] at a b ⊢
  | t :: ts, is, js, a, b => by
    cases is with
    | nil => simp [StandAll] at a
    | cons i is =>
      cases js with
      | nil => simp [StandAll] at b
      | cons j js =>
        simp only [StandAll] at a b
        rw [same_number hC h hs t i j a.1 b.1, same_numbers hC h hs ts is js a.2 b.2]
end

mutual
theorem same_term {w : World (Own × List Nat)} {s : Store (Own × List Nat)} : ∀ (t t' : Tree Own) (i : Nat), Stands C w s i t → Stands C w s i t' → t = t'
  | .node own parts, .node own' parts', i, a, b => by
    unfold Stands at a b
    obtain ⟨is, ei, ai⟩ := a
    obtain ⟨js, ej, aj⟩ := b
    rw [ei] at ej
    simp only [Option.some.injEq, Prod.mk.injEq] at ej
    obtain ⟨rfl, rfl⟩ := ej
    rw [same_terms parts parts' is ai aj]
theorem same_terms {w : World (Own × List Nat)} {s : Store (Own × List Nat)} :
    ∀ (ts ts' : List (Tree Own)) (is : List Nat), StandAll C w s is ts → StandAll C w s is ts' → ts = ts'
  | [], [], _, _, _ => rfl
  | [], _ :: _, is, a, b => by cases is <;> simp [StandAll] at a b
  | _ :: _, [], is, a, b => by cases is <;> simp [StandAll] at a b
  | t :: ts, t' :: ts', is, a, b => by
    cases is with
    | nil => simp [StandAll] at a
    | cons i is =>
      simp only [StandAll] at a b
      rw [same_term t t' i a.1 b.1, same_terms ts ts' is a.2 b.2]
end

/-- **Theorem.** Two numbers of a store are one exactly where the terms that they stand for are, whatever the store began with. So who compares terms by their numbers finds the same in every store, though the numbers aren't the same. -/
theorem numbers_are_one_where_terms_are (hC : 0 < C) {w : World (Own × List Nat)} (h : Comes C w) {u : Nat} {s : Store (Own × List Nat)} (hs : w.store u = some s)
    {t t' : Tree Own} {i j : Nat} (a : Stands C w s i t) (b : Stands C w s j t') : i = j ↔ t = t' := by
  constructor
  · rintro rfl; exact same_term C t t' i a b
  · rintro rfl; exact same_number C hC h hs t i j a b
end

/-! ### Controls -/

/-- One whose own numbers go on in the version's last chunk, right behind what's there. -/
def Store.onInTheMiddle (sv : Store Nat) : Store Nat := { sv with others := sv.len / 2, first := sv.index, index := fun _ => none, frozen := false }

/-- **Control.** Two stores that begin so with one version write at one place: what the first one finds as 8 is 9. -/
theorem bug_own_numbers_in_a_chunk_of_the_versions :
    let v : Store Nat := { chunk := fun c => if c = 0 then some 0 else none, index := put (fun _ => none) 7 (some 0), len := 1, frozen := true }
    let w : World Nat := { mem := put (fun _ _ => none) 0 (put (fun _ => none) 0 (some 7)), gave := 1 }
    let s := v.onInTheMiddle
    let writes (w : World Nat) (k : Nat) : World Nat := { w with mem := put w.mem 0 (put (w.mem 0) (s.len % 2) (some k)) }
    (s.with 8 s.len).find 8 = some 1 ∧ (writes (writes w 8) 9).node 2 (s.with 8 s.len) 1 = some 9 := by
  decide

/-- **Control.** A version that goes before a store that began with it: what the store has at a number is anything from then on. -/
theorem bug_the_version_goes_first :
    let v : Store Nat := { chunk := fun c => if c = 0 then some 0 else none, index := put (fun _ => none) 7 (some 0), len := 1, frozen := true }
    let w : World Nat := { mem := put (fun _ _ => none) 0 (put (fun _ => none) 0 (some 7)), gave := 1 }
    let s := Store.on 2 0 v false
    let after : World Nat := { w with mem := put w.mem 0 fun _ => some 5 }
    s.find 7 = some 0 ∧ w.node 2 s 0 = some 7 ∧ after.node 2 s 0 = some 5 := by
  decide
end Stores

/-! ## What's read for all, and what a session gets -/

namespace Reader

variable {Name Obj Own Stated Value : Type} [DecidableEq Name]

/-- What a constant is in a store, by its name: what it states, and its value where that's there. -/
abbrev Constants (Name Stated Value : Type) := Name → Option (Stated × Option Value)

/-- What there is to know of Lean's objects, for whoever reads them. Each has a table of his own (`Own`), whose numbers stand in his terms for metadata and for fields past 2^31. -/
structure Lean (Name Obj Own Stated Value : Type) where
  /-- The name that a constant says that it has. -/
  name : Obj → Name
  /-- What it states, and its value, if it has one, as they're read. `none` for what a store can't hold. -/
  states : Own → Obj → Option Stated
  value : Own → Obj → Option Value
  /-- Whether what it states has nothing of the reader's table, and is what a store can hold; and whether its value is so. -/
  plain : Obj → Bool
  plainValue : Obj → Bool
  /-- Then it's the same for everybody. -/
  anyones : ∀ c, plain c → ∀ a b, states a c = states b c
  anyonesValue : ∀ c, plainValue c → ∀ a b, value a c = value b c

variable (L : Lean Name Obj Own Stated Value)

/-- What a session with the table `σ` reads by itself of the constant `n`, from the import's map: what it states (`Loader::read_in`), and its value (`Loader::read_value`). One that has another name is none. -/
def alone (map : Name → Option Obj) (σ : Own) (n : Name) : Option Stated × Option Value :=
  match map n with
  | none => (none, none)
  | some c => if L.name c = n then (L.states σ c, L.value σ c) else (none, none)

/-- What one that began with `began` gets: what's there, else what it reads. -/
def gets (map : Name → Option Obj) (began : Constants Name Stated Value) (σ : Own) (n : Name) : Option Stated × Option Value :=
  match began n with
  | none => alone L map σ n
  | some (s, v) => (some s, v.or (alone L map σ n).2)

/-- What the next version has, and the names of those of which something stays out. -/
structure Next (Name Stated Value : Type) where
  env : Constants Name Stated Value := fun _ => none
  leftOut : Name → Bool := fun _ => false

/-- Reads what isn't there yet of the constant `n`, with its value if `value`, with the empty table `τ`. -/
def Next.read (map : Name → Option Obj) (τ : Own) (t : Next Name Stated Value) (n : Name) (value : Bool) : Next Name Stated Value :=
  let there := t.env n
  if there.any (fun its => !value || its.2.isSome) || t.leftOut n then t
  else match map n with
    | none => t
    | some c =>
      let out := { t with leftOut := put t.leftOut n true }
      match there.or ((L.states τ c).map (·, none)) with
      | none => out
      | some its =>
        let isWhole := L.name c = n ∧ (there = none → L.plain c) ∧ (value → L.plainValue c)
        if isWhole then { t with env := put t.env n (some (its.1, (if value then L.value τ c else none).or its.2)) } else out

/-- All that's there of the reading for all, and with what each session began. -/
structure World (Name Obj Stated Value : Type) where
  map : Name → Option Obj
  /-- Whether a region was freed since the import. -/
  freed : Bool := false
  asked : List (Name × Bool) := []
  /-- `none` after one who didn't come to the end. -/
  next : Option (Next Name Stated Value) := some {}
  newest : Option (Constants Name Stated Value) := none
  began : Nat → Constants Name Stated Value := fun _ _ => none

inductive Step : World Name Obj Stated Value → World Name Obj Stated Value → Prop
  /-- A session's store is made: it begins with the newest version, if there's one and nothing was freed. -/
  | begins {w} (t : Nat) : Step w { w with began := put w.began t (if w.freed then fun _ => none else w.newest.getD fun _ => none) }
  /-- A session hands in names: any at all. -/
  | handsIn {w} (names : List (Name × Bool)) : Step w { w with asked := w.asked ++ names }
  /-- One of those is read, whichever, by the one who has the lock. After a region was freed the map isn't asked. -/
  | reads {w} (τ : Own) (a : Name × Bool) (t : Next Name Stated Value) (one : a ∈ w.asked) (has : w.next = some t) (lies : w.freed = false) :
      Step w { w with next := some (t.read L w.map τ a.1 a.2), asked := w.asked.erase a }
  | leaves {w} (asked : List (Name × Bool)) : Step w { w with asked := asked }
  | publishes {w} (t : Next Name Stated Value) (has : w.next = some t) : Step w { w with newest := some t.env }
  | stops {w} : Step w { w with next := none }
  /-- What lies where the map was can be anything from then on. -/
  | frees {w} (map : Name → Option Obj) : Step w { w with map := map, freed := true }

inductive Comes (map : Name → Option Obj) : World Name Obj Stated Value → Prop
  | start : Comes map { map := map }
  | step {w w'} : Comes map w → Step L w w' → Comes map w'

/-- Each constant there is the import's of that name, as anybody reads it. -/
def Right (map : Name → Option Obj) (env : Constants Name Stated Value) : Prop :=
  ∀ n s v, env n = some (s, v) → ∃ c, map n = some c ∧ L.name c = n ∧ (∀ σ, L.states σ c = some s) ∧ ∀ x, v = some x → ∀ σ, L.value σ c = some x

theorem read_is_right {map : Name → Option Obj} {t : Next Name Stated Value} (h : Right L map t.env) (τ : Own) (n : Name) (value : Bool) :
    Right L map (t.read L map τ n value).env := by
  unfold Next.read
  intro m s v e
  dsimp only at e
  split at e
  · exact h m s v e
  split at e
  · exact h m s v e
  rename_i c hc
  split at e
  · exact h m s v e
  rename_i its hi
  split at e
  · rename_i whole
    obtain ⟨name, plain, plainV⟩ := whole
    by_cases l : m = n
    · subst l
      simp only [put, ite_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      -- what it states: what was there, which is right, or what was read
      have st : (∀ σ, L.states σ c = some its.1) ∧ ∀ x, its.2 = some x → ∀ σ, L.value σ c = some x := by
        cases there : t.env m with
        | some old =>
          rw [there] at hi; simp at hi; subst hi
          obtain ⟨c', hc', _, a, b⟩ := h m old.1 old.2 there
          rw [hc] at hc'; cases hc'
          exact ⟨a, b⟩
        | none =>
          rw [there] at hi; simp at hi
          obtain ⟨x, hx, rfl⟩ := hi
          exact ⟨fun σ => by rw [L.anyones c (plain there) σ τ]; exact hx, by simp⟩
      refine ⟨c, hc, name, st.1, ?_⟩
      intro x ex σ
      cases value with
      | false => simp at ex; exact st.2 x ex σ
      | true =>
        simp at ex
        rcases ex with ex | ⟨_, ex⟩
        · rw [L.anyonesValue c (plainV rfl) σ τ]; exact ex
        · exact st.2 x ex σ
    · simp only [put, l, ite_false] at e; exact h m s v e
  · exact h m s v e

/-- What's so at each moment. -/
structure Holds (map : Name → Option Obj) (w : World Name Obj Stated Value) : Prop where
  lies : w.freed = false → w.map = map
  next : ∀ t, w.next = some t → Right L map t.env
  newest : ∀ env, w.newest = some env → Right L map env
  began : ∀ t, Right L map (w.began t)

theorem holds {map : Name → Option Obj} {w : World Name Obj Stated Value} (h : Comes L map w) : Holds L map w := by
  have none_ : Right L map (fun _ => none) := by intro n s v e; cases e
  induction h with
  | start => exact ⟨fun _ => rfl, by rintro t ⟨⟩; exact none_, by simp, fun _ => none_⟩
  | step _ st ih =>
    obtain ⟨lies, next, newest, began⟩ := ih
    cases st with
    | begins t =>
      refine ⟨lies, next, newest, fun u => ?_⟩
      simp only [put]
      split
      · split
        · exact none_
        · unfold Option.getD
          split
          · exact newest _ (by assumption)
          · exact none_
      · exact began u
    | handsIn => exact ⟨lies, next, newest, began⟩
    | reads τ a t one has l =>
      refine ⟨lies, ?_, newest, began⟩
      rintro t' ⟨⟩
      rw [lies l]; exact read_is_right L (next t has) τ a.1 a.2
    | leaves => exact ⟨lies, next, newest, began⟩
    | publishes t has => exact ⟨lies, next, by rintro env ⟨⟩; exact next t has, began⟩
    | stops => exact ⟨lies, by simp, newest, began⟩
    | frees m => exact ⟨by simp, next, newest, began⟩

/-- **Theorem.** A session gets each constant as it would read it by itself, by the numbers of its own table: whatever the others asked for, handed in and read before it began and since, and whoever stopped in the middle. -/
theorem it_gets_what_it_would_read {map : Name → Option Obj} {w : World Name Obj Stated Value} (h : Comes L map w) (t : Nat) (σ : Own) (n : Name) :
    gets L map (w.began t) σ n = alone L map σ n := by
  unfold gets
  split
  · rfl
  · rename_i s v e
    obtain ⟨c, hc, name, a, b⟩ := (holds L h).began t n s v e
    have : alone L map σ n = (some s, L.value σ c) := by simp [alone, hc, name, a σ]
    rw [this]
    cases v with
    | none => rfl
    | some x => simp [b x rfl σ]

/-! ### Controls -/

/-- Constants that are numbers: each has its own for its name, but 50, which says that it's 5. What an odd one states has the number that the reader's table has for its metadata. -/
def small : Lean Nat Nat Nat Nat Nat where
  name c := if c = 50 then 5 else c
  states σ c := some (if c % 2 = 1 then 100 + σ else c)
  value _ c := some c
  plain c := c % 2 = 0
  plainValue _ := true
  anyones := by intro c h a b; simp at h; simp [h]
  anyonesValue := by intros; rfl

/-- **Control.** If what has metadata got in, a session with another table would get another one's number for it. -/
theorem bug_metadata_gets_in : let there := small.states 1 3
    gets small some (fun n => if n = 3 then there.map (·, none) else none) 2 3 ≠ alone small some 2 3 := by
  decide

/-- **Control.** If a session handed in its constants themselves, one of another map would get in: here 4, under the name 2. -/
theorem bug_constants_are_handed_in : let handedIn := small.states 0 4
    gets small some (fun n => if n = 2 then handedIn.map (·, none) else none) 0 2 ≠ alone small some 0 2 := by
  decide

/-- **Control.** If a constant's own name weren't asked for, a file's constant that says another one would be there for whoever begins with it, and for nobody who reads it by himself. -/
theorem bug_a_constant_under_anothers_name : let map := fun n => if n = 6 then some 50 else some n
    gets small map (fun n => if n = 6 then (small.states 0 50).map (·, none) else none) 0 6 ≠ alone small map 0 6 := by
  decide

end Reader

#print axioms Reader.it_gets_what_it_would_read
#print axioms Reader.bug_metadata_gets_in
#print axioms Reader.bug_constants_are_handed_in
#print axioms Reader.bug_a_constant_under_anothers_name
#print axioms Stores.it_begins_with_the_same
#print axioms Stores.what_is_there_stays
#print axioms Stores.one_number_for_a_term
#print axioms Stores.found_is_there
#print axioms Stores.numbers_are_one_where_terms_are
#print axioms Stores.bug_own_numbers_in_a_chunk_of_the_versions
#print axioms Stores.bug_the_version_goes_first

end ConstantsReadOnce

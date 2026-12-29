/-!
# An import that takes states from a kept one is a new import (spec 011 FR31, FR32, spec 044 FR17, FR18)

An import goes through the list of extensions, one place after another. For each it calls a function, which gets the modules' entries of that extension and gives its state.
The function can do more: read and write references, print, ask how many heartbeats there were, begin a task, and run the modules' initializers, which may change the list itself. Where the
process has an import of the same modules, some states are there already.

Only what nobody can tell from a new import may be taken: **the states that a function of Lean's own made of the entries, which does nothing else** (`Ext.own`). Every other
function is called as in a new import, at its place, with what there is then: a program's, and Lean's own that evaluate what the entries name (parsers, macros, elaborators). What
those make is what a program's code gave as it ran: it goes by an `initialize`d value, by a reference, by the heartbeats.

(Until Dec 29, 2026 parsers and macros were taken, too, where nothing was seen that they'd go by. There was always one thing more: an `initialize`d number that had been read from a reference, and
the count of heartbeats: two of the controls below. And a file that took a kept import whole didn't call the functions of a package's extensions at all.)

What's kept is kept by the extension's index, and an index can be in the list several times: a program can put a copy of one of Lean's tables behind all others, with another name or with a function of
its own. So the import notes at each place anew whether the state that's there now is one of these (`put`), and takes that back where an extension gets other entries (`giveOne`).

The same holds of the states that other threads make ahead of their turn, of the entries that the extensions had as the import began: `kept` has these then, and what follows is about them, too. (Until
Dec 29 such a state was taken whatever entries the extension had by then.)

What's proved, for any extensions, functions, entries, lists and worlds:

* `a_place_is_the_same`: at each place what's taken is what the function gives there, in every world: the same state, the same effects, in the same order.
* `the_import_is_the_same`: so the whole import ends with the same states and entries, in the same world, and with the same notes, whatever the initializers do to the list on the way.
* `kept_by_an_import`: what an import noted is right for the next one, whether it made the states or took them itself: so a kept import may be made of a kept one.
* `a_later_pass`: an initializer can register extensions while an import runs. Their entries are looked for among those alone that nobody had a name for before, and these are all that the modules have for
  them, unless a pass before gave entries to one of these names.
* Five controls: a state taken from a function that counts, one of other entries, a parser made with a number that was another one then, one that goes by the heartbeats, and a state that a second function
  made at the same index are each wrong somewhere.

**What it takes from the code:**

* Which function of an index is Lean's own and goes by the entries alone is said where Lean registers it (`note_step`), of that very function: a program that puts another one into the list gets it called.
  They're those of `registerSimplePersistentEnvExtension` and `registerSimpleScopedEnvExtension`, whose `addImportedFn` is a pure function of the entries by its type; Lean's own have no code behind that
  that reads anything else. `SLEAN_DEBUG=recheck` makes each state that's taken once more and compares.
* An extension's entries are those that the modules have under its name as the import gives them out. An initializer can give it another name afterwards: the kept import notes the names as they were
  (`Notes::gets`), and says nothing of one that got its entries under two.
* Two states that are made of the same entries by the same function are the same to a program; what it can tell is the address (`ptrEq`).

| here | in the code | as read |
|---|---|---|
| `State.takes`: which state is taken | `ports/slean-lean/src/env/module_data.rs` `handed_on` | `918ed298` |
| the same: that it's Lean's own function, and the import one of the same modules | `ports/slean-lean/src/env/module_data.rs` `ExtendBase::has_state_of` | `c326ea8b` |
| `giveOne`, `give`: the entries of each extension, by its name; `a_later_pass` | `ports/slean-lean/src/env/module_data.rs` `set_imported_entries_in` | `b502075e` |
| `a_later_pass`: what the first pass left | `ports/slean-lean/src/env/module_data.rs` `begins` | `4fb89a12` |
| the same: what a later one asks | `ports/slean-lean/src/env/module_data.rs` `take` | `6c181da8` |
| `loop` | `ports/slean-lean/src/env/module_data.rs` `finalize_loop` | `8ecc3dd7` |
| the same: an import of the same modules begins as a new one | `ports/slean-lean/src/env/module_data.rs` `import_again` | `96a1d674` |
| the same: that it can, having all entries | `ports/slean-lean/src/env/session_base.rs` `Kept::has_all_entries` | `4c3ddd6b` |
| `put`: what's noted of a state | `ports/slean-lean/src/env/session_base.rs` `Notes::is_made` | `9315d9b0` |
| `giveOne`: what's noted of the entries | `ports/slean-lean/src/env/session_base.rs` `Notes::gets` | `eb526f9f` |
| the notes, once the import is kept | `ports/slean-lean/src/env/session_base.rs` `Kept::of` | `e4fda2d2` |
| `Ext.own`: whether the function is the one of Lean's own | `ports/slean-lean/src/env/parallel_import.rs` `goes_by_entries` | `3213043f` |
| the same: said where it's registered | `ports/slean-lean/src/env/parallel_import.rs` `note_step` | `9af01296` |
| `State.takes`, of a state made ahead | `ports/slean-lean/src/env/parallel_import.rs` `Prefetch::take` | `f30c2bc3` |
| the same: what it's made of | `ports/slean-lean/src/env/parallel_import.rs` `start` | `43731a56` |
| that it did nothing but give the state | `ports/slean-lean/src/env/session_base.rs` `acting` | `7c2139d1` |
| the same of one that another thread calls | `ports/slean-lean/src/env/parallel_import.rs` `run` | `60037cf2` |
-/

namespace StatesHandedOn

/-- What code does: it ends with a value, or does something with the world and goes on by what came of it. -/
inductive Code (W : Type) (R : Type) : Type 1 where
  | gives (r : R)
  | does {A : Type} (act : W → A × W) (next : A → Code W R)

variable {W E S N : Type}

/-- What it ends with, and the world then. -/
def Code.run {R : Type} : Code W R → W → R × W
  | .gives r, w => (r, w)
  | .does act next, w => (next (act w).1).run (act w).2

/-- What an environment has of an extension: the modules' entries and its state. -/
structure Slot (E S : Type) where
  entries : List E
  state : S

/-- An import on its way: what each index has, and at which ones another import of the same modules would make the same state of the same entries. -/
structure State (E S : Type) where
  slots : Nat → Slot E S
  alike : Nat → Bool

/-- An extension at a place of the list: its index, and its function, which gets the entries and all states made so far. `own`: it's the one that Lean registered for this index, and that goes by the entries
alone. -/
structure Ext (W E S : Type) where
  idx : Nat
  own : Bool
  f : List E → (Nat → Slot E S) → Code W S

/-- What an import calls there. `known` are those functions of Lean's own, by the index. -/
def Ext.calls (known : Nat → List E → S) (ext : Ext W E S) (slots : Nat → Slot E S) : Code W S :=
  let its := (slots ext.idx).entries
  if ext.own then .gives (known ext.idx its) else ext.f its slots

/-- The state `s` is at the index `idx` from now on, and `alike` is noted of it. -/
def State.put (st : State E S) (idx : Nat) (s : S) (alike : Bool) : State E S where
  slots i := if i = idx then { st.slots i with state := s } else st.slots i
  alike i := if i = idx then alike else st.alike i

/-- The index `idx` has these entries from now on. Of its state, made of others, nothing is noted any more. -/
def State.giveOne (st : State E S) (idx : Nat) (entries : List E) : State E S where
  slots i := if i = idx then { st.slots i with entries } else st.slots i
  alike i := if i = idx then false else st.alike i

/-- Each of these indices gets its entries, one after the other. -/
def State.give (st : State E S) (its : List (Nat × List E)) : State E S :=
  its.foldl (fun st one => st.giveOne one.1 one.2) st

/-- What's noted is so. -/
def State.Right (known : Nat → List E → S) (st : State E S) : Prop :=
  ∀ i, st.alike i = true → (st.slots i).state = known i (st.slots i).entries

/-- What a kept import has for the place, if it's Lean's own function, the state is noted there, and `is` finds the entries the same. (It may say no where nothing is otherwise.) -/
def State.takes (kept : State E S) (is : List E → List E → Bool) (ext : Ext W E S) (slots : Nat → Slot E S) : Option S :=
  let its := kept.slots ext.idx
  if ext.own && kept.alike ext.idx && is (slots ext.idx).entries its.entries then some its.state else none

/-- A place of an import's: the state there, taken where that can be, else made; and what's noted. -/
def State.place (known : Nat → List E → S) (kept : Option (State E S)) (is : List E → List E → Bool) (st : State E S) (ext : Ext W E S) (w : W) : State E S × W :=
  match kept.bind (·.takes is ext st.slots) with
  | some s => (st.put ext.idx s true, w)
  | none =>
    let (s, w') := (ext.calls known st.slots).run w
    (st.put ext.idx s ext.own, w')

/-- **Theorem.** What's taken at a place is what the function gives there: the same state, the same effects, and the same is noted. -/
theorem a_place_is_the_same (known : Nat → List E → S) (kept : Option (State E S)) (right : ∀ k, kept = some k → k.Right known) (is : List E → List E → Bool)
    (same : ∀ a b, is a b = true → a = b) (st : State E S) (ext : Ext W E S) (w : W) :
    st.place known kept is ext w = st.place known none is ext w := by
  cases kept with
  | none => rfl
  | some k =>
    simp only [State.place, Option.bind_some, Option.bind_none, State.takes]
    split
    · next s h =>
      split at h
      · next goes =>
        simp only [Bool.and_eq_true] at goes
        obtain ⟨⟨own, noted⟩, its⟩ := goes
        cases h
        simp only [Ext.calls, own, ite_true, Code.run, right k rfl _ noted, same _ _ its]
      · cases h
    · rfl

/-- The loop of an import, `fuel` places of it from the place `i` on. The list is a reference: an initializer, which one of the functions runs, may put something else into it. `pass` says who gets which
entries after a place, by the world before it and the one behind it: where something was registered, each that stands behind the end that the list had gets the modules' entries of its name. -/
def loop (known : Nat → List E → S) (exts : W → List (Ext W E S)) (pass : W → W → List (Nat × List E)) (kept : Option (State E S)) (is : List E → List E → Bool) :
    Nat → Nat → State E S → W → State E S × W
  | 0, _, st, w => (st, w)
  | fuel + 1, i, st, w =>
    match (exts w)[i]? with
    | none => (st, w)
    | some ext =>
      let (st', w') := st.place known kept is ext w
      loop known exts pass kept is fuel (i + 1) (st'.give (pass w w')) w'

/-- **Theorem.** An import that has a kept one ends with the states, the entries and the notes, and in the world in which a new one ends, wherever one stops to look. -/
theorem the_import_is_the_same (known : Nat → List E → S) (exts : W → List (Ext W E S)) (pass : W → W → List (Nat × List E)) (kept : Option (State E S))
    (right : ∀ k, kept = some k → k.Right known) (is : List E → List E → Bool) (same : ∀ a b, is a b = true → a = b) (fuel i : Nat) (st : State E S) (w : W) :
    loop known exts pass kept is fuel i st w = loop known exts pass none is fuel i st w := by
  induction fuel generalizing i st w with
  | zero => rfl
  | succ fuel ih =>
    simp only [loop]
    split
    · rfl
    · rw [a_place_is_the_same known kept right is same]
      exact ih _ _ _

theorem right_put {known : Nat → List E → S} {st : State E S} (right : st.Right known) (idx : Nat) (s : S) (alike : Bool)
    (is : alike = true → s = known idx (st.slots idx).entries) : (st.put idx s alike).Right known := by
  intro i noted
  simp only [State.put] at noted ⊢
  split at noted
  · next h => subst h; simpa using is noted
  · next h => simpa [h] using right i noted

theorem right_giveOne {known : Nat → List E → S} {st : State E S} (right : st.Right known) (idx : Nat) (its : List E) : (st.giveOne idx its).Right known := by
  intro i noted
  simp only [State.giveOne] at noted ⊢
  split at noted
  · cases noted
  · next h => simpa [h] using right i noted

theorem right_give {known : Nat → List E → S} (its : List (Nat × List E)) (st : State E S) (right : st.Right known) : (st.give its).Right known := by
  induction its generalizing st with
  | nil => exact right
  | cons one its ih => exact ih _ (right_giveOne right _ _)

theorem right_place {known : Nat → List E → S} {st : State E S} (right : st.Right known) (is : List E → List E → Bool) (ext : Ext W E S) (w : W) :
    (st.place known none is ext w).1.Right known := by
  simp only [State.place, Option.bind_none]
  refine right_put right _ _ _ fun own => ?_
  simp only [Ext.calls, own, ite_true, Code.run]

/-- **Theorem.** What an import notes is right for the next one, whether it made the states or took them itself. -/
theorem kept_by_an_import (known : Nat → List E → S) (exts : W → List (Ext W E S)) (pass : W → W → List (Nat × List E)) (kept : Option (State E S))
    (right : ∀ k, kept = some k → k.Right known) (is : List E → List E → Bool) (same : ∀ a b, is a b = true → a = b) (fuel i : Nat) (st : State E S) (w : W)
    (begins : st.Right known) : (loop known exts pass kept is fuel i st w).1.Right known := by
  rw [the_import_is_the_same known exts pass kept right is same]
  induction fuel generalizing i st w with
  | zero => exact begins
  | succ fuel ih =>
    simp only [loop]
    split
    · exact begins
    · exact ih _ _ _ (right_give _ _ (right_place begins _ _ _))

/-- What's left for the passes behind the first one: of all entries of the modules, each with its name, at least those whose names have no hash of `had`, the names that got theirs before. -/
def Left (hash : N → Nat) (all left : List (N × E)) (had : List Nat) : Prop :=
  ∀ keep : N → Bool, (∀ n, keep n = true → hash n ∉ had) → left.filter (keep ·.1) = all.filter (keep ·.1)

/-- **Theorem.** A later pass that asks for names of which none had entries before finds for each all that the modules have, in their order, among what's left. What it leaves is right for the next one. -/
theorem a_later_pass [BEq N] [LawfulBEq N] (hash : N → Nat) (all left : List (N × E)) (had : List Nat) (is : Left hash all left had) (names : List N)
    (new : ∀ n ∈ names, hash n ∉ had) :
    (∀ n ∈ names, left.filter (·.1 == n) = all.filter (·.1 == n)) ∧
      Left hash all (left.filter fun e => !names.contains e.1) (names.map hash ++ had) := by
  constructor
  · intro n m
    exact is (· == n) fun a h => (eq_of_beq h) ▸ new n m
  · intro keep apart
    rw [List.filter_filter]
    have none (n : N) (h : keep n = true) : names.contains n = false := by
      cases c : names.contains n with
      | false => rfl
      | true => exact absurd (List.mem_append_left _ (List.mem_map_of_mem (List.contains_iff_mem.mp c))) (apart n h)
    have to (n : N) : (keep n && !names.contains n) = keep n := by
      cases h : keep n with
      | false => rfl
      | true => rw [none n h]; rfl
    simp only [to]
    exact is keep fun n h => fun m => apart n h (List.mem_append_right _ m)

/-- One for a name that had entries before goes through all entries, and leaves these as they were: that's right for the next one, too. -/
theorem a_pass_through_all (hash : N → Nat) (all left : List (N × E)) (had more : List Nat) (is : Left hash all left had) : Left hash all left (more ++ had) :=
  fun keep apart => is keep fun n h m => apart n h (List.mem_append_right _ m)

/-- And the first pass begins so. -/
theorem the_first_pass [BEq N] [LawfulBEq N] (hash : N → Nat) (all : List (N × E)) (names : List N) :
    Left hash all (all.filter fun e => !names.contains e.1) (names.map hash) := by
  have := (a_later_pass hash all all [] (fun _ _ => rfl) names (fun _ _ h => nomatch h)).2
  rwa [List.append_nil] at this

/-! ## Controls: what would be wrong -/

/-- A function that counts how often it was called, taken as if it were one of the entries: the second file's count stays as it was. -/
example : ∃ (f : Code Nat Nat) (state : Nat), f.run 0 = (state, 1) ∧ (Code.gives (W := Nat) state).run 0 ≠ f.run 0 :=
  ⟨.does (fun n => (0, n + 1)) .gives, 0, rfl, by decide⟩

/-- A state of other entries: the extension has another name now. -/
example : ∃ (known : List Nat → Nat) (es now : List Nat), known now ≠ known es :=
  ⟨List.length, [1, 2], [], by decide⟩

/-- A parser with the token that an `initialize`d number says, which the world has: it leaves the world as it is, and yet is another one where the number is. -/
example : ∃ (f : Code Nat Nat) (state : Nat), f.run 0 = (state, 0) ∧ f.run 5 ≠ (state, 5) :=
  ⟨.does (fun seed => (seed, seed)) fun seed => .gives (if seed = 0 then 1 else 2), 1, rfl, by decide⟩

/-- One that goes by the count of heartbeats, which every step before it moves on: of two imports of the same modules the second one has another. -/
example : ∃ (f : Code Nat Nat) (state : Nat), f.run 10 = (state, 11) ∧ (f.run 200).1 ≠ state :=
  ⟨.does (fun beats => (beats, beats + 1)) fun beats => .gives (if beats > 100 then 1 else 2), 2, rfl, by decide⟩

/-- An index that's in the list twice, the second time with a program's function, where the note of the first time isn't taken back (`put` with `true` for the second): what's noted isn't so. (perf-snapshot, Dec 29.) -/
example : ∃ (known : Nat → List Nat → Nat) (st : State Nat Nat), st.Right known ∧ ¬ (st.put 0 7 true).Right known :=
  ⟨fun _ es => es.length, ⟨fun _ => ⟨[1], 1⟩, fun _ => true⟩, fun _ _ => rfl, fun h => absurd (h 0 rfl) (by decide)⟩

/-- A later pass for a name that had entries before, given what's left alone: it finds none. -/
example : ∃ (all left : List (Nat × Nat)), Left id all left [3] ∧ left.filter (·.1 == 3) ≠ all.filter (·.1 == 3) :=
  ⟨[(3, 1), (4, 2)], [(4, 2)], fun keep apart => by
    have : keep 3 = false := by
      cases h : keep 3 with
      | false => rfl
      | true => exact absurd (List.mem_singleton.mpr rfl) (apart 3 h)
    simp [List.filter, this], by decide⟩

#print axioms a_place_is_the_same
#print axioms the_import_is_the_same
#print axioms kept_by_an_import
#print axioms a_later_pass
#print axioms a_pass_through_all
#print axioms the_first_pass

end StatesHandedOn

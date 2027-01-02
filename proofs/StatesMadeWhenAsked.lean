/-!
# What an extension makes of its imported entries, made when somebody asks for it (spec 017 FR59, FR72, FR101)

An import calls each extension's function once, with the modules' entries, and keeps what that gives: the extension's state. Two of Lean's own extensions have large ones that hardly any file
reads: `exportedAxiomsExt`, whose state is the entries themselves, module by module, and `specCacheExt`, whose state is a map made of them. An import leaves these to whoever asks first. This
file proves that no program can tell.

* `same_as_made_at_once`: for any number of imports, of environments made of one another and of threads, in any order of their steps: whatever anybody is given, he's given where each import
  makes everything at once.
* `stays`: a place that's made is never changed again. So Lean's code, which was given a state once, finds the same in it whenever it reads on, and nobody has to be told of that.
* `same_with_one_look`: whoever goes through all of a state's places once, and remembers that, gives what he gives who goes through them each time.
* `same_without_making`: whoever answers a question by the entries alone, and makes nothing, gives what he gives who makes the place first, as long as what he says is what's there once it's made. So a file that asks for
  three copies of functions makes no table of 34,000.
* `Controls`: Lean's code that's given a state nobody has made, and slean's own that looks where nothing is yet, find something else; so does everybody where the function goes by more than the
  entries, or where the entries are others by the time that it's called; or who remembers an array that's another one by now.

## What a step is

One thing that a thread does in one go. That holds of making a place, too, which takes long: `OnceLock` lets one thread put there what it's worth, and whoever comes meanwhile waits until that's there.
(What an array gets may be worked out by several threads: it's the same, and the first one's stays. It gets its elements first and its size last, `LArray::fill`.) A program that runs on several threads
is any order of all their steps.

* `imports`: an import lays the entries at new places, one for each module (`exportedAxiomsExt`) or one for all (`specCacheExt`).
* `adds`: slean's own function puts an entry into a state. It looks at what's new there alone: a map in its second stage has a table of its own for that, and `exportedAxiomsExt`'s function gives the
  state back as it was. So nothing is made for it, and the state that it gives has the same places.
* `asks`: slean's own function looks for one thing: in what's new, and then at the one place where it would be, which it makes first. Or it makes nothing, where the entries alone say it (`World.stepAlone`): what the table of
  copies has for a key is said so, and it's what Lean's table has (`a_copy_is_leans` of `proofs/CopiesByTheirKeys.lean`).
* `gives`: Lean's code gets a state, by whichever way (the table below), and all of its places are made first. It gives anything, and a state of its own: of places that it was given, and of things
  that it has made.
* `makes`: somebody makes a place for another reason: native code comes, or a field of an environment is read that has all states in it.

## What it takes from the code

* **The function goes by the entries alone** (`f`), whenever and wherever it's called: that of `specCacheExt` puts one entry after the other into an empty map, that of `exportedAxiomsExt` gives them
  back. Which extension may wait is said by the function that Lean registers, by that very one (`hands_on`), and not by a name: a program that puts another function into the list gets it called at
  the import, with entries that are there. The entries' heartbeats aren't counted, as at the import (`outside_heartbeats`, `make`).
* **The entries are those that the import found** (`Cell.waits`): they're read of the pack that it had open then, which is kept until they're there. Where a module's lie in an `.olean` file, a program can free that
  region and write over the file (`are_of_packs` says so of a table): what such a table is made of is there until then, and a table that waits is made before the region goes (`before_a_free`). One that nobody has any
  more is let go of there, so that nothing reads in the region later. (Who has an environment after he has freed its regions reads what's gone in stock Lean, too.)
* **Whoever gets a state is one of these.** Lean's code gets one from the functions in the table below, which are all that there are in `Lean.Environment` and `Lean.EnvExtension`; from the environment's
  own arrays, of whose reads slean is told (spec 043 FR20), which is also the way of the private `getStateImpl` and `modifyStateImpl`: they take such an array; or from native code, before which
  everything is made. Whether a function is slean's own is asked of it and of all that it holds
  (`is_own_through`).
* **An array that a thread has gone through stays what it is** (`seen`): the thread's memo has it, so nothing else comes to its address, and an object that two have is changed by neither. So an array that nobody
  else has isn't remembered, but gone through each time. Where the memo forgets one (another array takes its place, the thread rests, a file's region is freed), it's gone through again (`forgets`).
* Two objects that are made of the same entries are the same to a program but for their address (`ptrEq`), which is another one in each import.

| here | in the code | as read |
|---|---|---|
| which extension may wait | `ports/slean-lean/src/env/env_extension.rs` `looks_at_entries` | `ca47c2e0` |
| the same: by the function that Lean registers | `ports/slean-lean/src/env/env_extension.rs` `hands_on` | `7d0fb37e` |
| `imports`, where it may not: its entries are built, and the function is called | `ports/slean-lean/src/env/env_extension.rs` `imported_state` | `04b524ae` |
| `f` of `exportedAxiomsExt`; `adds`, there | `ports/slean-lean/src/env/collect_axioms.rs` `init_fn_exported_axioms_ext` | `27adcbc9` |
| the same: a file's own entry changes nothing | `ports/slean-lean/src/env/collect_axioms.rs` `eae_add_entry_l` | `70e17224` |
| `f` of `specCacheExt`; `adds`, there | `ports/slean-lean/src/compiler/lcnf/specialize.rs` `init_fn_spec_cache_ext` | `a53aef57` |
| the same: one entry | `ports/slean-tables/src/copies.rs` `add_entry` | `b7549f0d` |
| `f`, called later | `ports/slean-tables/src/copies.rs` `Imported::make` | `7d4d2e72` |
| the same: it's Lean's table (`the_table_is_leans` of `proofs/CopiesByTheirKeys.lean`) | `ports/slean-tables/src/copies.rs` `Imported::table` | `3c51b791` |
| `imports`: `Cell.waits`, for a module's entries | `ports/slean-lean/src/env/pack_read.rs` `defer` | `811911bf` |
| `imports`: `Cell.waits`, for the table of all | `ports/slean-tables/src/copies.rs` `state` | `aa004689` |
| the same: of these entries | `ports/slean-lean/src/compiler/lcnf/specialize.rs` `spec_cache_ext_startup::imported` | `20a9279b` |
| the same: whether a program can free some of them | `ports/slean-lean/src/env/pack_read.rs` `are_of_packs` | `d9992072` |
| `makes`: before it does | `engines/lean-obj/src/later.rs` `before_a_free` | `2a57976e` |
| the same: who says that it's about to | `engines/slean-rt/src/containers/regions.rs` `note_freed` | `27ef55a6` |
| the same: a place that says nothing yet | `engines/lean-obj/src/later.rs` `later` | `a364361a` |
| `Cell.make`, of a module's entries | `ports/slean-lean/src/env/pack_read.rs` `Deferred::build` | `1d09bc27` |
| the same: of many modules', on threads | `ports/slean-lean/src/env/pack_read.rs` `build_many` | `20d26f3f` |
| the same: once, whoever has worked them out | `ports/slean-lean/src/env/pack_read.rs` `Deferred::gets` | `4667be7b` |
| `Cell.make`, once, of the table | `engines/lean-obj/src/later.rs` `make` | `251ac5e5` |
| the same: what it's worth | `engines/lean-obj/src/later.rs` `fill` | `1a4a4149` |
| `asks`: one constant's axioms | `ports/slean-lean/src/env/collect_axioms.rs` `exported_find_q` | `709505c4` |
| `asks`: a copy of a function | `ports/slean-lean/src/compiler/lcnf/specialize.rs` `find_spec_cache_q` | `49139a41` |
| `World.stepAlone`: by the entries alone; where these say nothing the place is made | `ports/slean-tables/src/copies.rs` `Imported::find` | `1fa03b63` |
| the same: who asks the one and then the other | `engines/slean-rt/src/containers/hash_map.rs` `find_entry_with` | `8985df8c` |
| `gives`: `PersistentEnvExtension.getState` | `ports/slean-lean/src/env/environment.rs` `persistent_get_state` | `ae7118c0` |
| `gives`: `SimplePersistentEnvExtension.getState` | `ports/slean-lean/src/env/env_extension.rs` `simple_get_state` | `ad8394cc` |
| `gives`: `PersistentEnvExtension.modifyState` | `ports/slean-lean/src/env/environment.rs` `pems_lam_0` | `8a631c39` |
| `gives`: `PersistentEnvExtension.addEntry` | `ports/slean-lean/src/env/environment.rs` `pea_lam_0` | `aa0144d6` |
| `gives`: the replay of what a task has added | `ports/slean-lean/src/env/environment.rs` `rpeu_replay_lam` | `ac9b702d` |
| `gives`: the kernel's replay | `ports/slean-lean/src/env/environment.rs` `replay_kernel_port` | `d5477bf0` |
| `gives`: `exportEntriesFn` | `ports/slean-lean/src/env/module_data.rs` `compute_ext_entries_with` | `19dca591` |
| `gives`: `statsFn` | `ports/slean-lean/src/env/environment.rs` `display_stats` | `99157273` |
| `gives`: `EnvExtension.getState`, `modifyState`: the whole state | `ports/slean-lean/src/env/environment.rs` `with_entries_built` | `b425be1a` |
| the same, where a function gets it | `ports/slean-lean/src/env/environment.rs` `on_built_entries` | `52506f8b` |
| `World.makeAll`: all places of a state, or of what was made of the entries; `World.stepOnce`: unless this thread has gone through them | `ports/slean-lean/src/env/pack_read.rs` `build_in_state` | `3d3dfee3` |
| `seen`, by the array that has them | `engines/slean-rt/src/containers/id_memo.rs` `id_memo_peek` | `062bbf9b` |
| the same: what's remembered, and what's forgotten for it | `engines/slean-rt/src/containers/id_memo.rs` `id_memoized_read` | `023a5cfa` |
| `gives`: whether the function that gets it is slean's own | `ports/slean-lean/src/env/pack_read.rs` `build_what_it_made_for` | `426cd6c2` |
| the same: of all that it holds | `engines/lean-obj/src/states.rs` `is_own_through` | `083591a0` |
| the same: where a table lies in it | `ports/slean-lean/src/env/pack_read.rs` `map_in` | `ff95fef7` |
| the same: where the entries are what was made | `ports/slean-lean/src/env/pack_read.rs` `handed_on_in` | `814dc710` |
| `makes`: a field of an environment is read | `ports/slean-lean/src/env/pack_read.rs` `build_in_states` | `9bd518ee` |
| the same: whether anything waits in it | `ports/slean-lean/src/env/pack_read.rs` `entries_wait_in` | `cc83ce65` |
| `makes`: before native code | `ports/slean-lean/src/env/pack_read.rs` `build_all` | `6f09583f` |
-/

namespace StatesMadeWhenAsked

/-- Lean's library has these two under these names from v4.36 on. -/
theorem ite_eq_left {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h

variable {E S N V : Type}

/-- What lies at a place: what was made of the entries, or these alone. -/
inductive Cell (E S : Type) where
  | made (s : S)
  | waits (es : E)

/-- What it's worth: `f` is the extension's function. -/
def Cell.value (f : E → S) : Cell E S → S
  | .made s => s
  | .waits es => f es

/-- What somebody finds who looks there and makes nothing. `nothing` is what an array without elements is to him, or a map without buckets. -/
def Cell.found (nothing : S) : Cell E S → S
  | .made s => s
  | .waits _ => nothing

def Cell.make (f : E → S) (c : Cell E S) : Cell E S := .made (c.value f)

/-- An extension's state in an environment: what files have added since the import, and the places of what the import made. -/
structure State (N : Type) where
  new : N
  places : List Nat

/-- The memory. `has` are the states that there are, of all environments, the last one first. -/
structure World (E S N : Type) where
  cells : Nat → Option (Cell E S)
  next : Nat
  has : List (State N)

def World.empty : World E S N := ⟨fun _ => none, 0, []⟩

/-- One more place, with `c` there. -/
def World.add (w : World E S N) (c : Cell E S) : World E S N :=
  { w with cells := fun q => if q = w.next then some c else w.cells q, next := w.next + 1 }

/-- As many more as there are in the list, and which they are. -/
def World.addAll (w : World E S N) : List (Cell E S) → World E S N × List Nat
  | [] => (w, [])
  | c :: rest => let its := (w.add c).addAll rest; (its.1, w.next :: its.2)

def World.make (f : E → S) (w : World E S N) (p : Nat) : World E S N :=
  { w with cells := fun q => if q = p then (w.cells q).map (·.make f) else w.cells q }

def World.makeAll (f : E → S) (w : World E S N) (ps : List Nat) : World E S N := ps.foldl (·.make f) w

/-- What Lean's code finds at these places. -/
def World.look (nothing : S) (w : World E S N) (ps : List Nat) : List (Option S) := ps.map fun p => (w.cells p).map (·.found nothing)

/-- The places of a state that Lean's code gives: each is one that it was given, by its number there, or has something new. -/
def World.place (old : List Nat) (w : World E S N) : List (Nat ⊕ S) → World E S N × List Nat
  | [] => (w, [])
  | .inl k :: rest => let its := w.place old rest; (its.1, (old[k]?).toList ++ its.2)
  | .inr s :: rest => let its := (w.add (.made s)).place old rest; (its.1, w.next :: its.2)

/-- What a thread does. States are named by where they are in `has`. -/
inductive Step (E S N V : Type) where
  | imports (entries : List E) (none_yet : N)
  | adds (i : Nat) (add : N → N)
  | asks (i k : Nat) (first : N → Option V) (there : Option S → V)
  | gives (i : Nat) (says : N → List (Option S) → V) (gives : N → List (Option S) → N × List (Nat ⊕ S))
  | makes (p : Nat)

/-- What becomes of the world, and what the thread is given. `atOnce`: each import makes everything itself. `gate`: whoever looks at a place has made it first. -/
def World.step (f : E → S) (nothing : S) (atOnce gate : Bool) (w : World E S N) : Step E S N V → World E S N × Option V
  | .imports entries none_yet =>
    let (w, ps) := w.addAll (entries.map fun es => if atOnce then .made (f es) else .waits es)
    ({ w with has := ⟨none_yet, ps⟩ :: w.has }, none)
  | .adds i add =>
    match w.has[i]? with
    | none => (w, none)
    | some s => ({ w with has := { s with new := add s.new } :: w.has }, none)
  | .asks i k first there =>
    match w.has[i]? with
    | none => (w, none)
    | some s =>
      match first s.new with
      | some v => (w, some v)
      | none =>
        let its := (s.places[k]?).toList
        let w := if gate then w.makeAll f its else w
        (w, some (there (w.look nothing its).head?.join))
  | .gives i says gives =>
    match w.has[i]? with
    | none => (w, none)
    | some s =>
      let w := if gate then w.makeAll f s.places else w
      let finds := w.look nothing s.places
      let its := gives s.new finds
      let (w, ps) := w.place s.places its.2
      ({ w with has := ⟨its.1, ps⟩ :: w.has }, some (says s.new finds))
  | .makes p => (w.make f p, none)

/-- What all are given, in the order in which it comes. -/
def World.run (f : E → S) (nothing : S) (atOnce gate : Bool) (w : World E S N) : List (Step E S N V) → List (Option V)
  | [] => []
  | s :: rest => let its := w.step f nothing atOnce gate s; its.2 :: its.1.run f nothing atOnce gate rest

/-- Two worlds with the same states, whose places are worth the same. -/
def Same (f : E → S) (w u : World E S N) : Prop :=
  w.next = u.next ∧ w.has = u.has ∧ ∀ p, (w.cells p).map (·.value f) = (u.cells p).map (·.value f)

theorem Same.add {f : E → S} {w u : World E S N} (h : Same f w u) {c d : Cell E S} (is : c.value f = d.value f) : Same f (w.add c) (u.add d) := by
  obtain ⟨next, has, cells⟩ := h
  refine ⟨by simp [World.add, next], has, fun p => ?_⟩
  simp only [World.add, next]
  split
  · simp [is]
  · exact cells p

theorem Same.addAll {f : E → S} {cs ds : List (Cell E S)} (is : cs.map (·.value f) = ds.map (·.value f)) :
    ∀ {w u : World E S N}, Same f w u → Same f (w.addAll cs).1 (u.addAll ds).1 ∧ (w.addAll cs).2 = (u.addAll ds).2 := by
  induction cs generalizing ds with
  | nil =>
    intro w u h
    cases ds with
    | nil => exact ⟨h, rfl⟩
    | cons d ds => simp at is
  | cons c cs ih =>
    intro w u h
    cases ds with
    | nil => simp at is
    | cons d ds =>
      simp only [List.map_cons, List.cons.injEq] at is
      have := ih is.2 (h.add is.1)
      exact ⟨this.1, by simp only [World.addAll, h.1, this.2]⟩

theorem Same.make {f : E → S} {w u : World E S N} (h : Same f w u) (p q : Nat) : Same f (w.make f p) (u.make f q) := by
  refine ⟨h.1, h.2.1, fun r => ?_⟩
  have (w : World E S N) (p : Nat) : ((w.make f p).cells r).map (·.value f) = (w.cells r).map (·.value f) := by
    simp only [World.make]
    split <;> simp [Function.comp_def, Cell.make, Cell.value]
  rw [this, this]
  exact h.2.2 r

theorem Same.makeAll {f : E → S} {w u : World E S N} (h : Same f w u) (ps : List Nat) : Same f (w.makeAll f ps) (u.makeAll f ps) := by
  induction ps generalizing w u with
  | nil => exact h
  | cons p ps ih => exact ih (h.make p p)

theorem Same.refl (f : E → S) (w : World E S N) : Same f w w := ⟨rfl, rfl, fun _ => rfl⟩

/-- What's at a place that was made is what it's worth, whatever else is made then. -/
theorem made_at (f : E → S) (nothing : S) (ps : List Nat) :
    ∀ (w : World E S N) (p : Nat), (p ∈ ps ∨ (w.cells p).map (·.found nothing) = (w.cells p).map (·.value f)) →
      ((w.makeAll f ps).cells p).map (·.found nothing) = (w.cells p).map (·.value f) := by
  induction ps with
  | nil => intro w p h; simpa [World.makeAll] using h
  | cons q ps ih =>
    intro w p h
    have worth : ((w.make f q).cells p).map (·.value f) = (w.cells p).map (·.value f) := ((Same.refl f w).make q q |>.2.2 p) ▸ by
      simp only [World.make]
      split <;> simp [Function.comp_def, Cell.make, Cell.value]
    have := ih (w.make f q) p ?_
    · rw [worth] at this
      exact this
    · by_cases e : p = q
      · right
        subst e
        simp [World.make, Function.comp_def, Cell.make, Cell.value, Cell.found]
      · rcases h with h | h
        · left
          simpa [e] using h
        · right
          simpa [World.make, e] using h

theorem Same.look {f : E → S} {nothing : S} {w u : World E S N} (h : Same f w u) (ps : List Nat) : (w.makeAll f ps).look nothing ps = (u.makeAll f ps).look nothing ps := by
  simp only [World.look]
  refine List.map_congr_left fun p m => ?_
  rw [made_at f nothing ps w p (.inl m), made_at f nothing ps u p (.inl m)]
  exact h.2.2 p

theorem Same.place {f : E → S} (old : List Nat) (its : List (Nat ⊕ S)) :
    ∀ {w u : World E S N}, Same f w u → Same f (w.place old its).1 (u.place old its).1 ∧ (w.place old its).2 = (u.place old its).2 := by
  induction its with
  | nil => exact fun h => ⟨h, rfl⟩
  | cons one its ih =>
    intro w u h
    cases one with
    | inl k => exact ⟨(ih h).1, by simp only [World.place, (ih h).2]⟩
    | inr s =>
      have := ih (h.add (c := .made s) (d := .made s) rfl)
      exact ⟨this.1, by simp only [World.place, h.1, this.2]⟩

/-- A step in both worlds: they stay the same, and so is what the thread is given. -/
theorem Same.step {f : E → S} {nothing : S} {w u : World E S N} (h : Same f w u) (s : Step E S N V) (a b : Bool) :
    Same f (w.step f nothing a true s).1 (u.step f nothing b true s).1 ∧ (w.step f nothing a true s).2 = (u.step f nothing b true s).2 := by
  cases s with
  | imports entries none_yet =>
    have is : (entries.map fun es => if a then Cell.made (f es) else .waits es).map (·.value f) = (entries.map fun es => if b then Cell.made (f es) else .waits es).map (·.value f) := by
      simp only [List.map_map]
      refine List.map_congr_left fun es _ => ?_
      cases a <;> cases b <;> rfl
    have := Same.addAll is h
    exact ⟨⟨this.1.1, by simp only [World.step, this.2, this.1.2.1], this.1.2.2⟩, rfl⟩
  | adds i add =>
    simp only [World.step, h.2.1]
    split
    · exact ⟨h, rfl⟩
    · exact ⟨⟨h.1, rfl, h.2.2⟩, rfl⟩
  | asks i k first there =>
    simp only [World.step, h.2.1]
    split
    · exact ⟨h, rfl⟩
    · split
      · exact ⟨h, rfl⟩
      · exact ⟨h.makeAll _, by simp only [ite_true, h.look]⟩
  | gives i says gives =>
    simp only [World.step, h.2.1]
    split
    · exact ⟨h, rfl⟩
    · next s _ =>
      have := Same.place s.places (gives s.new ((u.makeAll f s.places).look nothing s.places)).2 (h.makeAll s.places)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simpa only [ite_true, h.look] using this.1.1
      · simp only [ite_true, h.look, this.2, this.1.2.1]
      · simpa only [ite_true, h.look] using this.1.2.2
      · simp only [ite_true, h.look]
  | makes p => exact ⟨h.make p p, rfl⟩

/-- **Theorem.** Whatever anybody is given, in any order of the steps, he's given where each import makes everything at once. -/
theorem same_as_made_at_once (f : E → S) (nothing : S) (steps : List (Step E S N V)) :
    World.empty.run f nothing false true steps = World.empty.run f nothing true true steps := by
  suffices ∀ w u : World E S N, Same f w u → w.run f nothing false true steps = u.run f nothing true true steps from this _ _ (Same.refl f _)
  induction steps with
  | nil => exact fun _ _ _ => rfl
  | cons s steps ih =>
    intro w u h
    have := h.step (nothing := nothing) s false true
    simp only [World.run, this.2, ih _ _ this.1]

/-! ## What's made stays -/

/-- Nothing lies behind the last place. -/
def World.Whole (w : World E S N) : Prop := ∀ p, w.next ≤ p → w.cells p = none

/-- `u` comes after `w`: what's made there is there still. -/
def After (w u : World E S N) : Prop := u.Whole ∧ ∀ p s, w.cells p = some (.made s) → u.cells p = some (.made s)

theorem After.trans {w u v : World E S N} (h : After w u) (h' : After u v) : After w v := ⟨h'.1, fun p s m => h'.2 p s (h.2 p s m)⟩

theorem after_add {w : World E S N} (h : w.Whole) (c : Cell E S) : After w (w.add c) := by
  constructor
  · intro p at_
    simp only [World.add] at at_ ⊢
    rw [ite_eq_right (by omega)]
    exact h p (by omega)
  · intro p s m
    have : p ≠ w.next := fun e => by rw [h p (by omega)] at m; cases m
    simpa [World.add, this] using m

theorem after_addAll (cs : List (Cell E S)) : ∀ {w : World E S N}, w.Whole → After w (w.addAll cs).1 := by
  induction cs with
  | nil => exact fun h => ⟨h, fun _ _ m => m⟩
  | cons c cs ih => exact fun h => (after_add h c).trans (ih (after_add h c).1)

theorem after_make (f : E → S) {w : World E S N} (h : w.Whole) (p : Nat) : After w (w.make f p) := by
  constructor
  · intro q at_
    simp only [World.make, h q at_]
    split <;> rfl
  · intro q s m
    simp only [World.make]
    split <;> simp [m, Cell.make, Cell.value]

theorem after_makeAll (f : E → S) (ps : List Nat) : ∀ {w : World E S N}, w.Whole → After w (w.makeAll f ps) := by
  induction ps with
  | nil => exact fun h => ⟨h, fun _ _ m => m⟩
  | cons p ps ih => exact fun h => (after_make f h p).trans (ih (after_make f h p).1)

theorem after_place (old : List Nat) (its : List (Nat ⊕ S)) : ∀ {w : World E S N}, w.Whole → After w (w.place old its).1 := by
  induction its with
  | nil => exact fun h => ⟨h, fun _ _ m => m⟩
  | cons one its ih =>
    intro w h
    cases one with
    | inl k => exact ih h
    | inr s => exact (after_add h _).trans (ih (after_add h _).1)

/-- **Theorem.** Whatever a thread does, a place that's made has the same from then on. -/
theorem stays (f : E → S) (nothing : S) (atOnce gate : Bool) {w : World E S N} (h : w.Whole) (s : Step E S N V) : After w (w.step f nothing atOnce gate s).1 := by
  cases s with
  | imports entries none_yet => exact after_addAll _ h
  | adds i add =>
    simp only [World.step]
    split <;> exact ⟨h, fun _ _ m => m⟩
  | asks i k first there =>
    simp only [World.step]
    split
    · exact ⟨h, fun _ _ m => m⟩
    · split
      · exact ⟨h, fun _ _ m => m⟩
      · cases gate
        · exact ⟨h, fun _ _ m => m⟩
        · exact after_makeAll f _ h
  | gives i says gives =>
    simp only [World.step]
    split
    · exact ⟨h, fun _ _ m => m⟩
    · cases gate
      · exact after_place _ _ h
      · exact (after_makeAll f _ h).trans (after_place _ _ (after_makeAll f _ h).1)
  | makes p => exact after_make f h p

/-- And it begins so. -/
theorem whole_at_first : (World.empty : World E S N).Whole := fun _ _ => rfl

/-! ## One look is enough

Whoever gives Lean's code a whole state has to make all of its places first. He remembers which lists of places he has gone through, and needn't go through one of them again: `same_with_one_look`. In the
code such a list is the array of all modules' entries, known by its address, which stands for one content as long as somebody has the array (`IdMemo` has it, and an array that others have isn't
changed). Each thread remembers for itself, and forgets again, so here any step may have forgotten. -/

/-- All of these places are there, and none of them waits. -/
def World.AllMade (w : World E S N) (ps : List Nat) : Prop := ∀ p ∈ ps, p < w.next ∧ ∀ es, w.cells p ≠ some (.waits es)

/-- The places of all states are there. -/
def World.Known (w : World E S N) : Prop := ∀ s ∈ w.has, ∀ p ∈ s.places, p < w.next

theorem make_of_made {f : E → S} {w : World E S N} {p : Nat} (h : ∀ es, w.cells p ≠ some (.waits es)) : w.make f p = w := by
  obtain ⟨cells, next, has⟩ := w
  simp only [World.make, World.mk.injEq, and_true]
  funext q
  split
  · next e =>
    subst e
    match m : cells q with
    | none => rfl
    | some (.made s) => rfl
    | some (.waits es) => exact absurd m (h es)
  · rfl

theorem makeAll_of_made {f : E → S} (ps : List Nat) : ∀ {w : World E S N}, w.AllMade ps → w.makeAll f ps = w := by
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    intro w h
    have : w.make f p = w := make_of_made (h p (.head _)).2
    simp only [World.makeAll, List.foldl_cons, this]
    exact ih fun q m => h q (.tail _ m)

/-- A step takes no place away, and lets none wait again. -/
structure Goes (w u : World E S N) : Prop where
  next : w.next ≤ u.next
  cells : ∀ p, p < w.next → (∀ es, w.cells p ≠ some (.waits es)) → ∀ es, u.cells p ≠ some (.waits es)

theorem Goes.refl (w : World E S N) : Goes w w := ⟨Nat.le_refl _, fun _ _ h => h⟩

theorem Goes.trans {w u v : World E S N} (h : Goes w u) (h' : Goes u v) : Goes w v :=
  ⟨Nat.le_trans h.next h'.next, fun p b n => h'.cells p (Nat.lt_of_lt_of_le b h.next) (h.cells p b n)⟩

theorem Goes.allMade {w u : World E S N} (h : Goes w u) {ps : List Nat} (m : w.AllMade ps) : u.AllMade ps :=
  fun p at_ => ⟨Nat.lt_of_lt_of_le (m p at_).1 h.next, h.cells p (m p at_).1 (m p at_).2⟩

theorem goes_add (w : World E S N) (c : Cell E S) : Goes w (w.add c) :=
  ⟨Nat.le_succ _, fun p b n es => by simpa [World.add, Nat.ne_of_lt b] using n es⟩

theorem goes_addAll (cs : List (Cell E S)) : ∀ w : World E S N, Goes w (w.addAll cs).1 ∧ ∀ p ∈ (w.addAll cs).2, p < (w.addAll cs).1.next := by
  induction cs with
  | nil => exact fun w => ⟨.refl w, fun _ m => nomatch m⟩
  | cons c cs ih =>
    intro w
    refine ⟨(goes_add w c).trans (ih _).1, fun p m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (ih (w.add c)).1.next
    · exact (ih _).2 p m

theorem goes_make (f : E → S) (w : World E S N) (p : Nat) : Goes w (w.make f p) := by
  refine ⟨Nat.le_refl _, fun q _ n es => ?_⟩
  simp only [World.make]
  split
  · match w.cells q with
    | none => simp
    | some c => simp [Cell.make]
  · exact n es

theorem goes_makeAll (f : E → S) (ps : List Nat) : ∀ w : World E S N, Goes w (w.makeAll f ps) := by
  induction ps with
  | nil => exact .refl
  | cons p ps ih => exact fun w => (goes_make f w p).trans (ih _)

theorem makeAll_has (f : E → S) (ps : List Nat) : ∀ w : World E S N, (w.makeAll f ps).has = w.has ∧ (w.makeAll f ps).next = w.next := by
  induction ps with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons p ps ih => exact fun w => ih (w.make f p)

/-- Who has gone through them has made them all. -/
theorem allMade_makeAll (f : E → S) (ps : List Nat) : ∀ {w : World E S N}, (∀ p ∈ ps, p < w.next) → (w.makeAll f ps).AllMade ps := by
  induction ps with
  | nil => exact fun _ _ m => nomatch m
  | cons p ps ih =>
    intro w b q m
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨(makeAll_has f _ w).2 ▸ b q (.head _), (goes_makeAll f ps (w.make f q)).cells q (b q (.head _)) fun es => ?_⟩
      simp only [World.make, ite_true]
      match w.cells q with
      | none => simp
      | some c => simp [Cell.make]
    · exact ih (w := w.make f p) (fun r m => b r (.tail _ m)) q m

theorem goes_place (old : List Nat) (its : List (Nat ⊕ S)) :
    ∀ w : World E S N, Goes w (w.place old its).1 ∧ ((∀ p ∈ old, p < w.next) → ∀ p ∈ (w.place old its).2, p < (w.place old its).1.next) := by
  induction its with
  | nil => exact fun w => ⟨.refl w, fun _ _ m => nomatch m⟩
  | cons one its ih =>
    intro w
    cases one with
    | inl k =>
      refine ⟨(ih w).1, fun b p m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · have := List.mem_of_getElem? (Option.mem_toList.mp m)
        exact Nat.lt_of_lt_of_le (b p this) (ih w).1.next
      · exact (ih w).2 b p m
    | inr s =>
      refine ⟨(goes_add w _).trans (ih _).1, fun b p m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (ih (w.add (.made s))).1.next
      · exact (ih _).2 (fun q m => Nat.lt_succ_of_lt (b q m)) p m

theorem addAll_has (cs : List (Cell E S)) : ∀ w : World E S N, (w.addAll cs).1.has = w.has := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons c cs ih => exact fun w => ih (w.add c)

theorem place_has (old : List Nat) (its : List (Nat ⊕ S)) : ∀ w : World E S N, (w.place old its).1.has = w.has := by
  induction its with
  | nil => exact fun _ => rfl
  | cons one its ih =>
    intro w
    cases one with
    | inl k => exact ih w
    | inr s => exact ih (w.add (.made s))

/-- One more state, of places that are there. -/
theorem Known.more {w u : World E S N} (k : w.Known) (h : Goes w u) (has : u.has = w.has) {s : State N} (b : ∀ p ∈ s.places, p < u.next) :
    World.Known { u with has := s :: u.has } := by
  intro t m p at_
  rcases List.mem_cons.mp m with rfl | m
  · exact b p at_
  · exact Nat.lt_of_lt_of_le (k t (has ▸ m) p at_) h.next

theorem goes_step (f : E → S) (nothing : S) (gate : Bool) {w : World E S N} (k : w.Known) (s : Step E S N V) :
    Goes w (w.step f nothing false gate s).1 ∧ (w.step f nothing false gate s).1.Known := by
  cases s with
  | imports entries none_yet =>
    have := goes_addAll (entries.map fun es => if false then Cell.made (f es) else .waits es) w
    exact ⟨⟨this.1.next, this.1.cells⟩, Known.more k this.1 (addAll_has _ w) this.2⟩
  | adds i add =>
    simp only [World.step]
    split
    · exact ⟨.refl w, k⟩
    · next s at_ => exact ⟨⟨Nat.le_refl _, fun _ _ h => h⟩, Known.more k (.refl w) rfl (k s (List.mem_of_getElem? at_))⟩
  | asks i j first there =>
    simp only [World.step]
    split
    · exact ⟨.refl w, k⟩
    · split
      · exact ⟨.refl w, k⟩
      · cases gate
        · exact ⟨.refl w, k⟩
        · refine ⟨goes_makeAll f _ w, fun t m p at_ => ?_⟩
          simp only [ite_true] at m ⊢
          rw [(makeAll_has f _ w).1] at m
          rw [(makeAll_has f _ w).2]
          exact k t m p at_
  | gives i says gives =>
    simp only [World.step]
    split
    · exact ⟨.refl w, k⟩
    · next s at_ =>
      have b := k s (List.mem_of_getElem? at_)
      cases gate
      · simp only [Bool.false_eq_true, ite_false]
        have := goes_place s.places (gives s.new (w.look nothing s.places)).2 w
        exact ⟨⟨this.1.next, this.1.cells⟩, Known.more k this.1 (place_has _ _ w) (this.2 b)⟩
      · simp only [ite_true]
        have made := goes_makeAll f s.places w
        have := goes_place s.places (gives s.new ((w.makeAll f s.places).look nothing s.places)).2 (w.makeAll f s.places)
        have all := made.trans this.1
        exact ⟨⟨all.next, all.cells⟩, Known.more k all ((place_has _ _ _).trans (makeAll_has f _ w).1) (this.2 fun p m => Nat.lt_of_lt_of_le (b p m) made.next)⟩
  | makes p => exact ⟨goes_make f w p, fun t m q at_ => k t m q at_⟩

/-- A step of somebody who remembers which places he has gone through (`seen`), or has forgotten it: he makes those of a state only if he doesn't know them. -/
def World.stepOnce (f : E → S) (nothing : S) (seen : List (List Nat)) (w : World E S N) (forgets : Bool) (s : Step E S N V) : (World E S N × Option V) × List (List Nat) :=
  match s with
  | .gives i says gives =>
    match w.has[i]? with
    | none => ((w, none), seen)
    | some its => (w.step f nothing false (forgets || !seen.contains its.places) (.gives i says gives), its.places :: seen)
  | s => (w.step f nothing false true s, seen)

def World.runOnce (f : E → S) (nothing : S) (seen : List (List Nat)) (w : World E S N) : List (Bool × Step E S N V) → List (Option V)
  | [] => []
  | (forgets, s) :: rest => let its := w.stepOnce f nothing seen forgets s; its.1.2 :: its.1.1.runOnce f nothing its.2 rest

theorem stepOnce_same (f : E → S) (nothing : S) {seen : List (List Nat)} {w : World E S N} (k : w.Known) (m : ∀ ps ∈ seen, w.AllMade ps) (forgets : Bool) (s : Step E S N V) :
    (w.stepOnce f nothing seen forgets s).1 = w.step f nothing false true s ∧ ∀ ps ∈ (w.stepOnce f nothing seen forgets s).2, (w.step f nothing false true s).1.AllMade ps := by
  have on := (goes_step f nothing true k s).1
  cases s with
  | gives i says gives =>
    simp only [World.stepOnce]
    split
    · next at_ => simp only [World.step, at_]; exact ⟨trivial, m⟩
    · next s at_ =>
      have b := k s (List.mem_of_getElem? at_)
      constructor
      · cases h : (forgets || !seen.contains s.places)
        · have : s.places ∈ seen := by
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq] at h
            exact h.2
          simp only [World.step, at_, Bool.false_eq_true, ite_false, ite_true, makeAll_of_made s.places (m _ this)]
        · rfl
      · intro ps at'
        rcases List.mem_cons.mp at' with rfl | at'
        · simp only [World.step, at_, ite_true]
          exact Goes.allMade ⟨(goes_place _ _ _).1.next, (goes_place _ _ _).1.cells⟩ (allMade_makeAll f s.places b)
        · exact on.allMade (m ps at')
  | imports | adds | asks | makes => exact ⟨rfl, fun ps at_ => on.allMade (m ps at_)⟩

/-- **Theorem.** Whoever goes through a state's places once is given what he's given who goes through them each time, whatever is forgotten and when. -/
theorem same_with_one_look (f : E → S) (nothing : S) (steps : List (Bool × Step E S N V)) :
    World.empty.runOnce f nothing [] steps = World.empty.run f nothing false true (steps.map (·.2)) := by
  suffices ∀ (seen : List (List Nat)) (w : World E S N), w.Known → (∀ ps ∈ seen, w.AllMade ps) → w.runOnce f nothing seen steps = w.run f nothing false true (steps.map (·.2)) from
    this [] _ (fun _ m => nomatch m) (fun _ m => nomatch m)
  induction steps with
  | nil => exact fun _ _ _ _ => rfl
  | cons one steps ih =>
    intro seen w k m
    obtain ⟨forgets, s⟩ := one
    have := stepOnce_same f nothing k m forgets s
    simp only [World.runOnce, World.run, List.map_cons, this.1]
    rw [ih _ _ (goes_step f nothing true k s).2 this.2]

/-! ## Nothing need be made for one question -/

/-- What's made on the way changes nothing of what anything is worth. -/
theorem same_makeAll (f : E → S) (ps : List Nat) : ∀ w : World E S N, Same f w (w.makeAll f ps) := by
  induction ps with
  | nil => exact .refl f
  | cons p ps ih =>
    intro w
    have one : Same f w (w.make f p) := by
      refine ⟨rfl, rfl, fun q => ?_⟩
      simp only [World.make]
      split <;> simp [Function.comp_def, Cell.make, Cell.value]
    have := ih (w.make f p)
    exact ⟨one.1.trans this.1, one.2.1.trans this.2.1, fun q => (one.2.2 q).trans (this.2.2 q)⟩

/-- A step of somebody who can answer a question by the entries alone (`alone`), where nothing is made of them yet: he makes nothing. -/
def World.stepAlone (f : E → S) (nothing : S) (w : World E S N) (alone : Option (E → V)) (s : Step E S N V) : World E S N × Option V :=
  match s, alone with
  | .asks i k first there, some alone =>
    match w.has[i]? with
    | none => (w, none)
    | some s =>
      match first s.new with
      | some v => (w, some v)
      | none =>
        match (s.places[k]?).bind w.cells with
        | some (.waits es) => (w, some (alone es))
        | some (.made x) => (w, some (there (some x)))
        | none => (w, some (there none))
  | s, _ => w.step f nothing false true s

def World.runAlone (f : E → S) (nothing : S) (w : World E S N) : List (Option (E → V) × Step E S N V) → List (Option V)
  | [] => []
  | (alone, s) :: rest => let its := w.stepAlone f nothing alone s; its.2 :: its.1.runAlone f nothing rest

/-- What he says by the entries is what he'd say of what's made of them. -/
def SaysRight (f : E → S) : Option (E → V) × Step E S N V → Prop
  | (some alone, .asks _ _ _ there) => ∀ es, alone es = there (some (f es))
  | _ => True

theorem Same.stepAlone {f : E → S} {nothing : S} {w u : World E S N} (h : Same f w u) (alone : Option (E → V)) (s : Step E S N V) (right : SaysRight f (alone, s)) :
    Same f (w.stepAlone f nothing alone s).1 (u.step f nothing false true s).1 ∧ (w.stepAlone f nothing alone s).2 = (u.step f nothing false true s).2 := by
  match s, alone with
  | .imports .., _ | .adds .., _ | .gives .., _ | .makes .., _ | .asks .., none => exact h.step _ false false
  | .asks i k first there, some alone =>
    simp only [World.stepAlone, World.step, h.2.1]
    split
    · exact ⟨h, rfl⟩
    · next s _ =>
      split
      · exact ⟨h, rfl⟩
      · have world : Same f w (u.makeAll f (s.places[k]?).toList) := by
          have := same_makeAll f (s.places[k]?).toList u
          exact ⟨h.1.trans this.1, h.2.1.trans this.2.1, fun q => (h.2.2 q).trans (this.2.2 q)⟩
        -- (what's there once it's made)
        have finds : ((u.makeAll f (s.places[k]?).toList).look nothing (s.places[k]?).toList).head?.join = ((s.places[k]?).bind w.cells).map (·.value f) := by
          cases at_ : s.places[k]? with
          | none => rfl
          | some p =>
            have := made_at f nothing [p] u p (.inl (.head _))
            simp only [Option.toList_some, World.look, List.map_cons, List.map_nil, List.head?_cons, Option.join_some, Option.bind_some, this]
            exact (h.2.2 p).symm
        simp only [ite_true, finds]
        split
        · next es is => exact ⟨world, by simp only [is, Option.map_some, Cell.value]; exact congrArg some (right es)⟩
        · next x is => exact ⟨world, by simp only [is, Option.map_some, Cell.value]⟩
        · next is => exact ⟨world, by simp only [is, Option.map_none]⟩

/-- **Theorem.** Who answers questions by the entries alone is given the same by everybody, and gives the same, as who makes each place first. -/
theorem same_without_making (f : E → S) (nothing : S) (steps : List (Option (E → V) × Step E S N V)) (right : ∀ s ∈ steps, SaysRight f s) :
    World.empty.runAlone f nothing steps = World.empty.run f nothing false true (steps.map (·.2)) := by
  suffices ∀ w u : World E S N, Same f w u → w.runAlone f nothing steps = u.run f nothing false true (steps.map (·.2)) from this _ _ (.refl f _)
  induction steps with
  | nil => exact fun _ _ _ => rfl
  | cons one steps ih =>
    intro w u h
    obtain ⟨alone, s⟩ := one
    have := h.stepAlone (nothing := nothing) alone s (right _ (.head _))
    simp only [World.runAlone, World.run, List.map_cons, this.2, ih (fun s m => right s (.tail _ m)) _ _ this.1]

/-! ## Controls: what would be wrong -/

namespace Controls

/-- Two modules' entries, and how many there are of each. -/
def two : List (List Nat) := [[5, 6], [7]]

/-- Lean's code that's given a state nobody has made (tests/lean/env/imported_states_by_getState.lean): none, where there are two and one. -/
example : (World.empty (E := List Nat) (S := Nat) (N := Unit)).run List.length 0 false false [.imports two (), .gives 0 (fun _ its => its) fun _ _ => ((), [])] ≠
    World.empty.run List.length 0 true false [.imports two (), .gives 0 (fun _ its => its) fun _ _ => ((), [])] := by decide

/-- slean's own that looks for one thing where nothing is yet. -/
example : (World.empty (E := List Nat) (S := Nat) (N := Unit)).run List.length 0 false false [.imports two (), .asks 0 1 (fun _ => none) id] ≠
    World.empty.run List.length 0 true false [.imports two (), .asks 0 1 (fun _ => none) id] := by decide

/-- A function that goes by a number that the process has, by then another one: made later, it gives something else. -/
example : ∃ (f : Nat → List Nat → Nat) (es : List Nat), f 0 es ≠ f 1 es := ⟨fun seed es => seed + es.length, [5], by decide⟩

/-- A file that's read when somebody asks, and not the one that the import found: a build has replaced it. -/
example : ∃ (file : Nat → List Nat) (f : List Nat → Nat), f (file 0) ≠ f (file 1) := ⟨fun t => if t = 0 then [5] else [5, 6], List.length, by decide⟩

/-- Who remembers an array by an address where another one lies by now, or one that has been changed since: the two places there are taken for made. -/
example : (World.empty (E := List Nat) (S := Nat) (N := Unit)).runOnce List.length 0 [[0, 1]] [(false, .imports two ()), (false, .gives 0 (fun _ its => its) fun _ _ => ((), []))] ≠
    World.empty.run List.length 0 false true [.imports two (), .gives 0 (fun _ its => its) fun _ _ => ((), [])] := by decide

/-- An answer by the entries that isn't what the table has: the first one of two copies with one key, where Lean's `insert` leaves the last one. -/
example : (World.empty (E := List Nat) (S := Option Nat) (N := Unit)).runAlone List.getLast? none [(none, .imports [[5, 6]] ()), (some List.head?, .asks 0 0 (fun _ => none) Option.join)] ≠
    World.empty.run List.getLast? none false true [.imports [[5, 6]] (), .asks 0 0 (fun _ => none) Option.join] := by decide

end Controls

#print axioms same_as_made_at_once
#print axioms stays
#print axioms whole_at_first
#print axioms same_with_one_look
#print axioms same_without_making

end StatesMadeWhenAsked

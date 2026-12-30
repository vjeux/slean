/-!
# An import that takes states from a kept one is a new import (spec 011 FR31, FR32, spec 044 FR17, FR18)

An import goes through the list of extensions, one place after another. For each it calls a function, which gets the modules' entries of that extension and gives its state.
The function can do more: read and write references, print, ask how many heartbeats there were, begin a task, and run the modules' initializers, which may change the list itself. Where the
process has an import of the same modules, some states are there already.

Only what nobody can tell from a new import may be taken: **a state that a function of Lean's own made, where all that it went by is known and is the same now** (`Known.takes`). That's

1. the modules' entries of the extension, and what else the modules say, the entries of another extension among it (since v4.37 simp sets and instances go by the modules' summaries of theirs);
2. what those references of Lean's own hold that the function reads (`Own.reads`): an attribute's builtin table;
3. the constants that it evaluates (`Own.evaluates`): each has to be *everyone's* (`Everyones`): the same value wherever it's evaluated, and nothing else done;
4. the tables of Lean's own in which the code of such a constant is looked up.

One that does anything else is called in each import, at its place, with what there is then, and so is every program's.

**The count of heartbeats alone can be otherwise.** A state that's taken counts what it took as it was made. Made again it takes a little less, as some of what it's made of is there already (a control below shows
one). (`import Lean`, whose states take 344,000 heartbeats where a program imports it a second time, counts about 1% more by that. slean's counts aren't stock Lean's anyway: "Heartbeats" in DIFFERENCES.md.) So what's
said of a whole import is said of two worlds that are the same but for that, where no function goes by the count (`Known.Blind`); one that does finds another count there than in a new import. What an import
notes is right for the next one in any case.

(Until Dec 29, 2026 parsers and macros were taken wherever nothing was seen that they'd go by. There was always one thing more: an `initialize`d number that had been read from a reference, and
the count of heartbeats: two of the controls below. And a file that took a kept import whole didn't call the functions of a package's extensions at all. Then, for a day, only states were taken that
follow from the entries alone, and builds of many files with one header took up to three times as long.)

What's kept is kept by the extension's index, and an index can be in the list several times: a program can put a copy of one of Lean's tables behind all others, with another name or with a function of
its own. So the import notes at each place anew how the state that's there now was made (`put`), and takes that back where an extension gets other entries (`giveOne`).

The same holds of the states that other threads make ahead of their turn, of the entries that the extensions had as the import began: `kept` has these then, and what follows is about them, too.

What's proved, for any extensions, functions, entries, lists and worlds:

* `the_state_is_everyones`: a function of Lean's own that did nothing else and evaluated only constants that are everyone's gives the same state in every world in which Lean's references hold the same.
* `a_place_is_the_same`: at each place what's taken is what the function gives there, in every world, and it does nothing else there but take heartbeats.
* `the_import_is_the_same`: so the whole import ends with the same states and entries, in the same world but for the heartbeats, and with the same notes, whatever the initializers do to the list on the way.
* `kept_by_an_import`: what an import noted is right for the next one, whether it made the states or took them itself: so a kept import may be made of a kept one.
* `a_later_pass`: an initializer can register extensions while an import runs. Their entries are looked for among those alone that nobody had a name for before, and these are all that the modules have for
  them, unless a pass before gave entries to one of these names.
* Controls, each a way in which something would be wrong: a state taken from a function that counts, one of other entries, one that began with other aliases, one whose constant was found in a table that
  has another name now, a parser made with a number that was another one then, one that goes by the heartbeats, and a state that a second function made at the same index.

**What it takes from the code:**

* Which function of an index is Lean's own, and what it reads, is said where Lean registers it (`note_step`), of that very function: a program that puts another one into the list gets it called.
  Those that go by the entries alone are those of `registerSimplePersistentEnvExtension` and `registerSimpleScopedEnvExtension`, whose `addImportedFn` is a pure function of the entries by its type,
  and those of `registerSimpleScopedEnvExtensionWithSummaries`, which looks up the summaries, another extension's entries, in the environment, and the constants that the modules have. (What an import kept
  has the summaries that a state was made of beside it, and they're compared as its entries are: `handed_on`.)
  The others are those of the attributes with a table (macros, elaborators, delaborators), and the namespaces'.
  **The parsers' is each import's own:** since v4.37 it evaluates nothing. Whoever uses a parser first does, in the environment of the import that has it, and the parser stays as that made it; so a state
  that's handed on would have parsers made of what was `initialize`d for others.
* **That such a function did nothing else is seen as it runs** (`Own.asks`): it's a step (`slean_base::step`, spec 027 FR75), which is spoiled by a program's code, by a reference that isn't one of
  those named, by the state of another extension, a task, a panic's message or anything outside Lean. What it writes into one of its references is seen by what that holds in the end.
* What's evaluated is looked up in the modules' data by names. So it's the same for the same modules, as long as Lean's own extensions have the names that they had, and the options are the same.
* Whether a constant is everyone's is worked out from all the code that computing it can run (`Known.right`, `slean_ir::fixed`): it's made of literals and of functions that are the same each time, reads
  nothing that an initializer sets, and holds no closure that could tell whose environment it has. Or it's a variable or a function of Lean's own library, which stock Lean has compiled.
* What a reference holds is compared as an object, not by its contents: where it's the very same one, it holds the same.
* An extension's entries are those that the modules have under its name as the import gives them out. An initializer can give it another name afterwards: the kept import notes the names as they were
  (`Notes::gets`), and says nothing of one that got its entries under two.
* A module's entries can wait in its file until somebody reads them (spec 017 FR59): `entries` are those that the file has. Whoever calls a function that may look at them has them built before
  (`imported_state`), and one that isn't known never to look counts as one that may. Two of Lean's own only keep them, and are known by what they hold (`hands_on`): the axioms that constants
  rest on (`exportedAxiomsExt`), and the copies that `specialize` made, which are put into their map once somebody asks for one, and built before that. Whoever gives a program's code what such
  a function made has them built then (`build_what_it_made`). Building them is no part of a step: they're built once, for good, of what the file says, so whoever calls the function again finds the very
  same objects (`build_many`).
* Two states that are made of the same by the same function are the same to a program; what it can tell is the address (`ptrEq`).
* `SLEAN_DEBUG=recheck` makes each state that's taken once more, and compares: closures by the function that they run and by what it's given (`lean_obj::graph::Walk::runs`).

| here | in the code | as read |
|---|---|---|
| `Known.takes`: which state is taken, and `Made.beats`: with the heartbeats that it took | `ports/slean-lean/src/env/module_data.rs` `handed_on` | `13892602` |
| the same: that it's Lean's own function, and the import one of the same modules | `ports/slean-lean/src/env/module_data.rs` `ExtendBase::has_state_of` | `836f5301` |
| `Asks.held`, and that all that was evaluated is everyone's | `ports/slean-lean/src/env/made_of.rs` `MadeOf::is_the_same_now` | `756c8c61` |
| `Asks.held` | `ports/slean-lean/src/env/made_of.rs` `MadeOf::holds_the_same` | `cce3fce6` |
| what a reference holds | `ports/slean-lean/src/env/made_of.rs` `held` | `41dace6b` |
| `Asks.tables` | `ports/slean-lean/src/env/session_base.rs` `Kept::is_alike` | `2b8e1dcd` |
| the same: the names that Lean's own have, and the options | `ports/slean-lean/src/env/session_base.rs` `Notes::tables` | `8f397678` |
| the same: the options | `ports/slean-lean/src/env/session_base.rs` `Notes::has` | `461eeb9f` |
| `Known.makes`: what's noted of a state | `ports/slean-lean/src/env/made_of.rs` `making` | `42b66d9a` |
| `Own.asks`: what it evaluates is listed | `ports/slean-lean/src/env/made_of.rs` `evaluates` | `7b428a9f` |
| the same, where it's evaluated | `ports/slean-lean/src/env/environment.rs` `eval_const` | `281d8cbc` |
| `Known.is`, `Known.right` | `engines/slean-ir/src/fixed.rs` `is_everyones` | `743838dc` |
| the same, of all that was evaluated | `ports/slean-ir-capi/src/lib.rs` `slean_ir_are_everyones` | `7177717a` |
| `giveOne`, `give`: the entries of each extension, by its name; `a_later_pass` | `ports/slean-lean/src/env/module_data.rs` `set_imported_entries_in` | `c7970415` |
| `a_later_pass`: what the first pass left | `ports/slean-lean/src/env/module_data.rs` `begins` | `4fb89a12` |
| the same: what a later one asks | `ports/slean-lean/src/env/module_data.rs` `take` | `6c181da8` |
| `loop` | `ports/slean-lean/src/env/module_data.rs` `finalize_loop` | `3a833263` |
| the same: an import of the same modules begins as a new one | `ports/slean-lean/src/env/module_data.rs` `import_again` | `306b9ba3` |
| the same: that it can, having all entries | `ports/slean-lean/src/env/session_base.rs` `Kept::has_all_entries` | `4c3ddd6b` |
| `put`: what's noted of a state | `ports/slean-lean/src/env/session_base.rs` `Notes::is_made` | `601d3438` |
| `giveOne`: what's noted of the entries | `ports/slean-lean/src/env/session_base.rs` `Notes::gets` | `ebe2428f` |
| the notes, once the import is kept | `ports/slean-lean/src/env/session_base.rs` `Kept::of` | `98fbcac9` |
| `Ext.own`: whether the function is the one of Lean's own, and what it reads | `ports/slean-lean/src/env/parallel_import.rs` `goes_by` | `084ba7ac` |
| the same: said where it's registered | `ports/slean-lean/src/env/parallel_import.rs` `note_step` | `6f200b64` |
| the same: what it reads | `ports/slean-lean/src/env/parallel_import.rs` `note_reads` | `b0ece49c` |
| that the parsers' is none of them | `ports/slean-lean/src/parser/parser_ext_startup.rs` `init_fn_parser_extension` | `643156fe` |
| `Own.reads` of an attribute's | `ports/slean-lean/src/env/keyed_decls_attribute.rs` `init` | `ca3f7ad8` |
| `Own.reads` of the namespaces': none | `ports/slean-lean/src/env/olean_db_startup.rs` `init_fn_namespaces_ext` | `5d232eb6` |
| `Known.takes`, of a state made ahead | `ports/slean-lean/src/env/parallel_import.rs` `Prefetch::take` | `245b9691` |
| the same: what it's made of | `ports/slean-lean/src/env/parallel_import.rs` `start` | `84a7b593` |
| `Known.makes`: every function is called there, in the loop and on another thread, and has the entries built before if it may look at them | `ports/slean-lean/src/env/env_extension.rs` `imported_state` | `04b524ae` |
| the same: it may, unless it's one that gives one thing whatever they are, or only hands them on, or runs `mkInitial` again | `ports/slean-lean/src/env/env_extension.rs` `looks_at_entries` | `ca47c2e0` |
| the same: they're built beside the step | `ports/slean-lean/src/env/pack_read.rs` `build_many` | `20d26f3f` |
| the same: one that only hands them on | `ports/slean-lean/src/env/env_extension.rs` `hands_on` | `7d0fb37e` |
| the same: the copies, which are looked at only once they're built | `ports/slean-lean/src/compiler/lcnf/specialize.rs` `Imported::state` | `cea9e469` |
| the same: a program's code is given what such a one made, with all that waits in it built | `ports/slean-lean/src/env/pack_read.rs` `build_what_it_made` | `e751e00f` |
| the same: a function is, unless nothing but slean's own code runs in it | `ports/slean-lean/src/env/pack_read.rs` `build_what_it_made_for` | `a9e6ffb1` |
| the same: such a one | `engines/lean-obj/src/closure.rs` `Closure::always` | `e431adb1` |
| the same: how it's known | `engines/lean-obj/src/closure.rs` `Closure::is_always` | `85e705fe` |
| that it did nothing but give the state | `ports/slean-lean/src/env/session_base.rs` `acting` | `7c2139d1` |
| the same of one that another thread calls | `ports/slean-lean/src/env/parallel_import.rs` `run` | `ce184c93` |
-/

namespace StatesHandedOn

/-- What code does: it ends with a value, or does something with the world and goes on by what came of it. -/
inductive Code (W : Type) (X : Type) : Type 1 where
  | gives (x : X)
  | does {A : Type} (act : W → A × W) (next : A → Code W X)

variable {W R E S N C V H T : Type}

/-- What it ends with, and the world then. -/
def Code.run {X : Type} : Code W X → W → X × W
  | .gives x, w => (x, w)
  | .does act next, w => (next (act w).1).run (act w).2

/-- What there is outside of a function of Lean's own: the count of heartbeats, which `beat` moves on, and `rest`, all but that; of this what Lean's references hold. -/
structure Outside (W R H : Type) where
  rest : W → R
  held : R → H
  count : W → Nat
  beat : Nat → W → W
  beats (n : Nat) (w : W) : rest (beat n w) = rest w

/-- What a function of Lean's own does, once it has its entries: it takes heartbeats, reads Lean's references, evaluates constants, each chosen by what came before, and gives a state. Or it does anything
else. -/
inductive Own (W H C V S : Type) : Type 1 where
  | gives (s : S)
  | beats (n : Nat) (next : Own W H C V S)
  | reads (next : H → Own W H C V S)
  | evaluates (c : C) (next : V → Own W H C V S)
  | does {A : Type} (act : W → A × W) (next : A → Own W H C V S)

/-- What it gives, and the world then. A constant's own code can do anything. -/
def Own.run (o : Outside W R H) (eval : C → Code W V) : Own W H C V S → W → S × W
  | .gives s, w => (s, w)
  | .beats n next, w => next.run o eval (o.beat n w)
  | .reads next, w => (next (o.held (o.rest w))).run o eval w
  | .evaluates c next, w => (next ((eval c).run w).1).run o eval ((eval c).run w).2
  | .does act next, w => (next (act w).1).run o eval (act w).2

/-- The constants that it evaluates there; `none` where it did something else. -/
def Own.asks (o : Outside W R H) (eval : C → Code W V) : Own W H C V S → W → Option (List C)
  | .gives _, _ => some []
  | .beats n next, w => next.asks o eval (o.beat n w)
  | .reads next, w => (next (o.held (o.rest w))).asks o eval w
  | .evaluates c next, w => ((next ((eval c).run w).1).asks o eval ((eval c).run w).2).map (c :: ·)
  | .does .., _ => none

/-- The constant `c` is everyone's: evaluating it gives the same value in every world, and does nothing else but take heartbeats, here more and there fewer. -/
def Everyones (o : Outside W R H) (eval : C → Code W V) (c : C) : Prop :=
  ∃ v, ∀ w, ((eval c).run w).1 = v ∧ o.rest ((eval c).run w).2 = o.rest w

/-- **Theorem.** A function of Lean's own that did nothing else, and where each constant that it evaluated is everyone's, does the same in every world in which Lean's references hold the same: it gives the same
state, evaluates the same constants, and leaves that world as it is, but for the heartbeats. -/
theorem the_state_is_everyones (o : Outside W R H) (eval : C → Code W V) (f : Own W H C V S) (w w' : W) (cs : List C) (asked : f.asks o eval w = some cs)
    (its : ∀ c ∈ cs, Everyones o eval c) (same : o.held (o.rest w') = o.held (o.rest w)) :
    f.asks o eval w' = some cs ∧ (f.run o eval w').1 = (f.run o eval w).1 ∧ o.rest (f.run o eval w').2 = o.rest w' := by
  induction f generalizing w w' cs with
  | gives s => exact ⟨asked, rfl, rfl⟩
  | beats n next ih =>
    obtain ⟨a, s, r⟩ := ih (o.beat n w) (o.beat n w') cs asked its (by rw [o.beats, o.beats, same])
    exact ⟨a, s, r.trans (o.beats n w')⟩
  | reads next ih =>
    simp only [Own.asks, Own.run, same]
    exact ih _ w w' cs asked its same
  | evaluates c next ih =>
    simp only [Own.asks, Option.map_eq_some_iff] at asked
    obtain ⟨more, asked, rfl⟩ := asked
    obtain ⟨v, is⟩ := its c (List.mem_cons_self ..)
    obtain ⟨here, rest⟩ := is w
    obtain ⟨here', rest'⟩ := is w'
    rw [here] at asked
    obtain ⟨a, s, r⟩ := ih v _ ((eval c).run w').2 more asked (fun d hd => its d (List.mem_cons_of_mem _ hd)) (by rw [rest, rest', same])
    simp only [Own.asks, Own.run, here, here']
    exact ⟨by rw [a]; rfl, s, r.trans rest'⟩
  | does act next _ => cases asked

/-- What an environment has of an extension: the modules' entries and its state. -/
structure Slot (E S : Type) where
  entries : List E
  state : S

/-- Of what a state was made that another import of the same modules can have: what Lean's references held, the tables of Lean's own in which the code of what's evaluated is looked up, and what was
evaluated. -/
structure Of (H T C : Type) where
  held : H
  tables : T
  evaluated : List C

/-- How it was made: of what, and how many heartbeats it took. -/
structure Made (H T C : Type) where
  of : Of H T C
  beats : Nat

/-- An import on its way: what each index has, and how the states were made that another import of the same modules can have. -/
structure State (E S H T C : Type) where
  slots : Nat → Slot E S
  alike : Nat → Option (Made H T C)

/-- An extension at a place of the list: its index, and its function, which gets the entries and all states made so far. `own`: it's the one that Lean registered for this index, and it's known what that does. -/
structure Ext (W E S : Type) where
  idx : Nat
  own : Bool
  f : List E → (Nat → Slot E S) → Code W S

/-- What's the same for all imports of these modules. -/
structure Known (W R E S H T C V : Type) where
  outside : Outside W R H
  /-- The functions of Lean's own, by the index. -/
  own : Nat → List E → Own W H C V S
  /-- The tables of Lean's own, by the entries that the extensions have. -/
  tables : (Nat → List E) → T
  /-- What evaluating a constant does, whose code is looked up in these. -/
  eval : T → C → Code W V
  /-- Whether a constant is everyone's, as slean-ir works it out: it may say no where one is. -/
  is : T → C → Bool
  right (t : T) (c : C) : is t c = true → Everyones outside (eval t) c

variable (k : Known W R E S H T C V)

/-- The tables that an import has now. -/
def Known.now (slots : Nat → Slot E S) : T := k.tables fun i => (slots i).entries

/-- What an import calls there: the state, how it was made if another one can have it, and the world then. -/
def Known.makes (ext : Ext W E S) (slots : Nat → Slot E S) (w : W) : S × Option (Made H T C) × W :=
  let its := (slots ext.idx).entries
  let t := k.now slots
  if ext.own then
    let r := (k.own ext.idx its).run k.outside (k.eval t) w
    let asked := (k.own ext.idx its).asks k.outside (k.eval t) w
    (r.1, asked.map fun cs => ⟨⟨k.outside.held (k.outside.rest w), t, cs⟩, k.outside.count r.2 - k.outside.count w⟩, r.2)
  else
    let r := (ext.f its slots).run w
    (r.1, none, r.2)

/-- The state `s` is at the index `idx` from now on, and `alike` is noted of it. -/
def State.put (st : State E S H T C) (idx : Nat) (s : S) (alike : Option (Made H T C)) : State E S H T C where
  slots i := if i = idx then { st.slots i with state := s } else st.slots i
  alike i := if i = idx then alike else st.alike i

/-- The index `idx` has these entries from now on. Of its state, made of others, nothing is noted any more. -/
def State.giveOne (st : State E S H T C) (idx : Nat) (entries : List E) : State E S H T C where
  slots i := if i = idx then { st.slots i with entries } else st.slots i
  alike i := if i = idx then none else st.alike i

/-- Each of these indices gets its entries, one after the other. -/
def State.give (st : State E S H T C) (its : List (Nat × List E)) : State E S H T C :=
  its.foldl (fun st one => st.giveOne one.1 one.2) st

/-- Two that are the same, but for the heartbeats that are noted. -/
def State.Like (a b : State E S H T C) : Prop :=
  a.slots = b.slots ∧ ∀ i, (a.alike i).map Made.of = (b.alike i).map Made.of

/-- What's noted is so: where all that was evaluated is everyone's, the function gives this state and does nothing but take heartbeats, wherever Lean's references hold what's noted, and Lean's tables are
those. -/
def Known.Right (st : State E S H T C) : Prop :=
  ∀ i made, st.alike i = some made → made.of.evaluated.all (k.is made.of.tables) = true → ∀ w, k.outside.held (k.outside.rest w) = made.of.held →
    let f := k.own i (st.slots i).entries
    f.asks k.outside (k.eval made.of.tables) w = some made.of.evaluated ∧ (f.run k.outside (k.eval made.of.tables) w).1 = (st.slots i).state ∧
      k.outside.rest (f.run k.outside (k.eval made.of.tables) w).2 = k.outside.rest w

/-- How it's asked whether two are the same. (It may say no where they are.) -/
structure Asks (E H T : Type) where
  entries : List E → List E → Bool
  held : H → H → Bool
  tables : T → T → Bool
  same_entries {a b : List E} : entries a b = true → a = b
  same_held {a b : H} : held a b = true → a = b
  same_tables {a b : T} : tables a b = true → a = b

variable (is : Asks E H T)

/-- What a kept import has for the place, if it's Lean's own function, how the state was made is noted there, and all of that is the same here. -/
def Known.takes (kept : State E S H T C) (ext : Ext W E S) (slots : Nat → Slot E S) (w : W) : Option (S × Made H T C) :=
  let its := kept.slots ext.idx
  (kept.alike ext.idx).bind fun made =>
    let same := is.entries (slots ext.idx).entries its.entries && is.held (k.outside.held (k.outside.rest w)) made.of.held && is.tables (k.now slots) made.of.tables
    if ext.own && same && made.of.evaluated.all (k.is made.of.tables) then some (its.state, made) else none

/-- A place of an import's: the state there, taken where that can be, else made; and what's noted. -/
def Known.place (kept : Option (State E S H T C)) (st : State E S H T C) (ext : Ext W E S) (w : W) : State E S H T C × W :=
  match kept.bind (k.takes is · ext st.slots w) with
  | some (s, made) => (st.put ext.idx s (some made), k.outside.beat made.beats w)
  | none =>
    let (s, alike, w') := k.makes ext st.slots w
    (st.put ext.idx s alike, w')

/-- What `takes` says yes to. -/
theorem taken {had : State E S H T C} {st : State E S H T C} {ext : Ext W E S} {w : W} {s : S} {made : Made H T C} (h : k.takes is had ext st.slots w = some (s, made)) :
    ext.own = true ∧ had.alike ext.idx = some made ∧ s = (had.slots ext.idx).state ∧ (st.slots ext.idx).entries = (had.slots ext.idx).entries ∧
      k.outside.held (k.outside.rest w) = made.of.held ∧ k.now st.slots = made.of.tables ∧ made.of.evaluated.all (k.is made.of.tables) = true := by
  simp only [Known.takes] at h
  obtain ⟨made', noted, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next goes =>
    simp only [Bool.and_eq_true] at goes
    obtain ⟨⟨own, ⟨its, held⟩, tables⟩, all⟩ := goes
    cases h
    exact ⟨own, noted, rfl, is.same_entries its, is.same_held held, is.same_tables tables, all⟩
  · cases h

theorem like_put {a b : State E S H T C} (like : a.Like b) (idx : Nat) (s : S) {m n : Option (Made H T C)} (of : m.map Made.of = n.map Made.of) : (a.put idx s m).Like (b.put idx s n) := by
  constructor
  · funext i
    simp only [State.put, like.1]
  · intro i
    simp only [State.put]
    split
    · exact of
    · exact like.2 i

/-- **Theorem.** What's taken at a place is what the function gives there: the same state, and the same is noted. And the function does nothing else there but take heartbeats, some of which it may have taken once
more than is counted, or once less. -/
theorem a_place_is_the_same (kept : Option (State E S H T C)) (right : ∀ s, kept = some s → k.Right s) (st : State E S H T C) (ext : Ext W E S) (w : W) :
    (k.place is kept st ext w).1.Like (k.place is none st ext w).1 ∧ k.outside.rest (k.place is kept st ext w).2 = k.outside.rest (k.place is none st ext w).2 := by
  cases kept with
  | none => exact ⟨⟨rfl, fun _ => rfl⟩, rfl⟩
  | some had =>
    simp only [Known.place, Option.bind_some, Option.bind_none]
    split
    · next s made h =>
      obtain ⟨own, noted, rfl, its, held, tables, all⟩ := taken k is h
      obtain ⟨asked, state, rest⟩ := right had rfl _ _ noted all w held
      simp only [Known.makes, own, ite_true, its, tables, asked, Option.map_some]
      rw [state]
      exact ⟨like_put ⟨rfl, fun _ => rfl⟩ _ _ (by simp only [Option.map_some, held]), (k.outside.beats _ _).trans rest.symm⟩
    · exact ⟨⟨rfl, fun _ => rfl⟩, rfl⟩

/-- What's done doesn't go by the count of heartbeats: in two worlds that are the same but for that it gives the same, and leaves two that are the same but for that. -/
def Outside.Blind (o : Outside W R H) {X : Type} (r : W → X × W) : Prop :=
  ∀ w w', o.rest w = o.rest w' → (r w).1 = (r w').1 ∧ o.rest (r w).2 = o.rest (r w').2

/-- No function of these extensions goes by the count of heartbeats, a program's or Lean's own, nor does what they evaluate. -/
def Known.Blind (exts : R → List (Ext W E S)) : Prop :=
  (∀ r, ∀ ext ∈ exts r, ∀ its slots, k.outside.Blind (ext.f its slots).run) ∧
    ∀ i its t, k.outside.Blind ((k.own i its).run k.outside (k.eval t)) ∧
      ∀ w w', k.outside.rest w = k.outside.rest w' → (k.own i its).asks k.outside (k.eval t) w = (k.own i its).asks k.outside (k.eval t) w'

theorem State.Like.trans {a b c : State E S H T C} (h : a.Like b) (g : b.Like c) : a.Like c :=
  ⟨h.1.trans g.1, fun i => (h.2 i).trans (g.2 i)⟩

/-- A new import's place, in two worlds that are the same but for the heartbeats. -/
theorem a_new_place_is_blind {exts : R → List (Ext W E S)} (blind : k.Blind exts) {a b : State E S H T C} (like : a.Like b) {ext : Ext W E S} {w w' : W} (same : k.outside.rest w = k.outside.rest w')
    (m : ext ∈ exts (k.outside.rest w)) :
    (k.place is none a ext w).1.Like (k.place is none b ext w').1 ∧ k.outside.rest (k.place is none a ext w).2 = k.outside.rest (k.place is none b ext w').2 := by
  simp only [Known.place, Option.bind_none, Known.makes, like.1]
  split
  · obtain ⟨ran, asks⟩ := blind.2 ext.idx (b.slots ext.idx).entries (k.now b.slots)
    obtain ⟨state, rest⟩ := ran w w' same
    refine ⟨?_, rest⟩
    simp only [state]
    exact like_put like _ _ (by simp only [asks w w' same, Option.map_map, Function.comp_def, same])
  · obtain ⟨state, rest⟩ := blind.1 _ ext m (b.slots ext.idx).entries b.slots w w' same
    refine ⟨?_, rest⟩
    simp only [state]
    exact like_put like _ _ rfl

theorem like_giveOne {a b : State E S H T C} (like : a.Like b) (idx : Nat) (its : List E) : (a.giveOne idx its).Like (b.giveOne idx its) := by
  constructor
  · funext i
    simp only [State.giveOne, like.1]
  · intro i
    simp only [State.giveOne]
    split
    · rfl
    · exact like.2 i

theorem like_give (its : List (Nat × List E)) {a b : State E S H T C} (like : a.Like b) : (a.give its).Like (b.give its) := by
  induction its generalizing a b with
  | nil => exact like
  | cons one its ih => exact ih (like_giveOne like _ _)

/-- The loop of an import, `fuel` places of it from the place `i` on. The list is a reference: an initializer, which one of the functions runs, may put something else into it. `pass` says who gets which
entries after a place, by the world before it and the one behind it: where something was registered, each that stands behind the end that the list had gets the modules' entries of its name. -/
def loop (exts : R → List (Ext W E S)) (pass : R → R → List (Nat × List E)) (kept : Option (State E S H T C)) : Nat → Nat → State E S H T C → W → State E S H T C × W
  | 0, _, st, w => (st, w)
  | fuel + 1, i, st, w =>
    match (exts (k.outside.rest w))[i]? with
    | none => (st, w)
    | some ext =>
      let (st', w') := k.place is kept st ext w
      loop exts pass kept fuel (i + 1) (st'.give (pass (k.outside.rest w) (k.outside.rest w'))) w'

/-- **Theorem.** An import that has a kept one ends with the states, the entries and the notes of a new one, and in a world that's the same but for the heartbeats, wherever one stops to look: where none of the
functions that it calls goes by these. -/
theorem the_import_is_the_same (exts : R → List (Ext W E S)) (blind : k.Blind exts) (pass : R → R → List (Nat × List E)) (kept : Option (State E S H T C)) (right : ∀ s, kept = some s → k.Right s)
    (fuel i : Nat) (a b : State E S H T C) (like : a.Like b) (w w' : W) (same : k.outside.rest w = k.outside.rest w') :
    (loop k is exts pass kept fuel i a w).1.Like (loop k is exts pass none fuel i b w').1 ∧
      k.outside.rest (loop k is exts pass kept fuel i a w).2 = k.outside.rest (loop k is exts pass none fuel i b w').2 := by
  induction fuel generalizing i a b w w' with
  | zero => exact ⟨like, same⟩
  | succ fuel ih =>
    simp only [loop, ← same]
    split
    · exact ⟨like, same⟩
    · next ext at_i =>
      obtain ⟨l, r⟩ := a_place_is_the_same k is kept right a ext w
      obtain ⟨l', r'⟩ := a_new_place_is_blind k is blind like same (List.mem_of_getElem? at_i)
      have rest := r.trans r'
      rw [rest]
      exact ih _ _ _ (like_give _ (l.trans l')) _ _ rest

theorem right_like {a b : State E S H T C} (like : a.Like b) (right : k.Right b) : k.Right a := by
  intro i made noted all w held
  have of := like.2 i
  rw [noted] at of
  obtain ⟨made', noted', of⟩ := Option.map_eq_some_iff.mp of.symm
  rw [like.1]
  have := right i made' noted'
  rw [of] at this
  exact this all w held

theorem right_giveOne {st : State E S H T C} (right : k.Right st) (idx : Nat) (its : List E) : k.Right (st.giveOne idx its) := by
  intro i made noted
  simp only [State.giveOne] at noted ⊢
  split at noted
  · cases noted
  · next h => simpa only [h, ite_false] using right i made noted

theorem right_give (its : List (Nat × List E)) (st : State E S H T C) (right : k.Right st) : k.Right (st.give its) := by
  induction its generalizing st with
  | nil => exact right
  | cons one its ih => exact ih _ (right_giveOne k right _ _)

theorem right_new_place {st : State E S H T C} (right : k.Right st) (ext : Ext W E S) (w : W) : k.Right (k.place is none st ext w).1 := by
  intro i made noted
  simp only [Known.place, Option.bind_none, State.put] at noted ⊢
  split at noted
  · next h =>
    subst h
    simp only [Known.makes, ite_true] at noted ⊢
    split at noted
    · next own =>
      simp only [own, ite_true] at noted ⊢
      obtain ⟨cs, asked, rfl⟩ := Option.map_eq_some_iff.mp noted
      intro all w' held
      exact the_state_is_everyones _ _ _ w w' cs asked (fun c hc => k.right _ c (List.all_eq_true.mp all c hc)) held
    · cases noted
  · next h => simpa only [h, ite_false] using right i made noted

/-- **Theorem.** What an import notes is right for the next one, whether it made the states or took them itself, and whatever its functions go by. -/
theorem kept_by_an_import (exts : R → List (Ext W E S)) (pass : R → R → List (Nat × List E)) (kept : Option (State E S H T C)) (right : ∀ s, kept = some s → k.Right s) (fuel i : Nat)
    (st : State E S H T C) (w : W) (begins : k.Right st) : k.Right (loop k is exts pass kept fuel i st w).1 := by
  induction fuel generalizing i st w with
  | zero => exact begins
  | succ fuel ih =>
    simp only [loop]
    split
    · exact begins
    · next ext _ => exact ih _ _ _ (right_give k _ _ (right_like k (a_place_is_the_same k is kept right st ext w).1 (right_new_place k is begins ext w)))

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

/-- A function that counts how often it was called, taken as if it did nothing else: the second file's count stays as it was. -/
example : ∃ (f : Code Nat Nat) (state : Nat), f.run 0 = (state, 1) ∧ (Code.gives (W := Nat) state).run 0 ≠ f.run 0 :=
  ⟨.does (fun n => (0, n + 1)) .gives, 0, rfl, by decide⟩

/-- A state of other entries: the extension has another name now. -/
example : ∃ (known : List Nat → Nat) (es now : List Nat), known now ≠ known es :=
  ⟨List.length, [1, 2], [], by decide⟩

/-- A world for what follows: what Lean's references hold, and the count of heartbeats. -/
def simple : Outside (Nat × Nat) Nat Nat where
  rest w := w.1
  held r := r
  count w := w.2
  beat n w := (w.1, w.2 + n)
  beats _ _ := rfl

/-- A parser that an alias stands for, where a program gave the alias another one: the function did nothing but read, and the parser that the kept import has is the old one. -/
example : ∃ (f : Own (Nat × Nat) Nat Nat Nat Nat) (eval : Nat → Code (Nat × Nat) Nat), f.asks simple eval (1, 0) = some [] ∧ (f.run simple eval (2, 0)).1 ≠ (f.run simple eval (1, 0)).1 :=
  ⟨.reads .gives, fun _ => .gives 0, rfl, by decide⟩

/-- A parser with the token that an `initialize`d number says, which the world has: evaluating it leaves the world as it is, and yet it's another one where the number is. So its constant isn't everyone's. -/
example : ∃ (eval : Nat → Code (Nat × Nat) Nat), (∀ w, ((eval 0).run w).2 = w) ∧ ¬ Everyones simple eval 0 :=
  ⟨fun _ => .does (fun w => (w.1, w)) fun seed => .gives (if seed = 0 then 1 else 2), fun _ => rfl, fun ⟨_, h⟩ => absurd ((h (0, 0)).1.trans (h (5, 0)).1.symm) (by decide)⟩

/-- One that goes by the count of heartbeats, which every step before it moves on: of two imports of the same modules the second one has another. -/
example : ∃ (eval : Nat → Code (Nat × Nat) Nat), ¬ Everyones simple eval 0 :=
  ⟨fun _ => .does (fun w => (w.2, w)) fun beats => .gives (if beats > 100 then 1 else 2), fun ⟨_, h⟩ => absurd ((h (0, 0)).1.trans (h (0, 200)).1.symm) (by decide)⟩

/-- And why nothing is said of the count: a constant that's everyone's takes fewer heartbeats the second time, where something that it's made of is there already. -/
example : ∃ (eval : Nat → Code (Nat × Nat) Nat), Everyones simple eval 0 ∧ ((eval 0).run (0, 0)).2.2 = 5 ∧ ((eval 0).run (0, 5)).2.2 = 5 :=
  ⟨fun _ => .does (fun w => ((), (w.1, if w.2 = 0 then 5 else w.2))) fun _ => .gives 1, ⟨1, fun _ => ⟨rfl, rfl⟩⟩, rfl, rfl⟩

/-- A constant that's everyone's by the code that one table has, where a program gave that table another name: the code is another one, or there's none. -/
example : ∃ (eval : Bool → Nat → Code (Nat × Nat) Nat) (f : Own (Nat × Nat) Nat Nat Nat Nat), (∀ t, Everyones simple (eval t) 0) ∧ (f.run simple (eval true) (0, 0)).1 ≠ (f.run simple (eval false) (0, 0)).1 :=
  ⟨fun t _ => .gives (if t then 1 else 2), .evaluates 0 .gives, fun t => ⟨if t then 1 else 2, fun _ => ⟨rfl, rfl⟩⟩, by decide⟩

/-- An index that's in the list twice, the second time with a program's function, where the note of the first time isn't taken back: what's noted isn't so. (perf-snapshot, Dec 29.) -/
example : ∃ (k : Known (Nat × Nat) Nat Nat Nat Nat Unit Nat Nat) (st : State Nat Nat Nat Unit Nat) (made : Made Nat Unit Nat), k.Right st ∧ st.alike 0 = some made ∧ ¬ k.Right (st.put 0 7 (some made)) :=
  ⟨⟨simple, fun _ es => .gives es.length, fun _ => (), fun _ _ => .gives 0, fun _ _ => false, fun _ _ h => nomatch h⟩, ⟨fun _ => ⟨[1], 1⟩, fun _ => some ⟨⟨0, (), []⟩, 0⟩⟩, ⟨⟨0, (), []⟩, 0⟩,
    fun _ _ h => by cases h; exact fun _ _ _ => ⟨rfl, rfl, rfl⟩, rfl, fun h => absurd (h 0 _ rfl rfl (0, 0) rfl).2.1 (by decide)⟩

/-- A later pass for a name that had entries before, given what's left alone: it finds none. -/
example : ∃ (all left : List (Nat × Nat)), Left id all left [3] ∧ left.filter (·.1 == 3) ≠ all.filter (·.1 == 3) :=
  ⟨[(3, 1), (4, 2)], [(4, 2)], fun keep apart => by
    have : keep 3 = false := by
      cases h : keep 3 with
      | false => rfl
      | true => exact absurd (List.mem_singleton.mpr rfl) (apart 3 h)
    simp [List.filter, this], by decide⟩

#print axioms the_state_is_everyones
#print axioms a_place_is_the_same
#print axioms the_import_is_the_same
#print axioms kept_by_an_import
#print axioms a_later_pass
#print axioms a_pass_through_all
#print axioms the_first_pass

end StatesHandedOn

/-!
# An import gives each extension the entries that its modules have for it (`ports/slean-lean/src/env/module_data.rs`, spec 017 FR27)

Each module has a list of arrays, one for each extension that it has entries for, by the extension's name. Lean goes through these lists and puts each array into the row of the extension's state that's the module's (`setImportedEntries`, and
`setImportedIREntries` for what the code's files have: `{ s with importedEntries := s.importedEntries.set! modIdx entries }`). An import of Mathlib has 93,000 arrays, and with each Lean compares names and takes a state apart and puts it together again.

slean does these two things otherwise. It goes by a number that the process has for each name, which a module's list has beside the array since the module was made (`Listed`), and it puts the arrays into tables of its own (`Tables`), which the
states get at the end. **What is to be shown:** they're the same states.

* `by_number`: a number is one name's, so what's found for the number is what's found for the name, also where several extensions have one name (the last one's), or the list has none.
* `the_same_states`: a state is given something, one array after the other, or its table is, and the state has that in the end. So for each state, whatever was there before, in whatever order, and also where two extensions have one.
* Of an extension without a state Lean says that it's invalid, each time, and goes on; slean says it as often, ahead of all others (`Tables::is_invalid`).

| here | in the code | as read |
|---|---|---|
| `number`: of a module's list, with its array | `ports/slean-lean/src/env/pack_read.rs` `Builder::entries` | `bd677b30` |
| the same: the process's, which no other name has | `ports/slean-lean/src/env/import_walk.rs` `number` | `ea3b535a` |
| the list, kept by the address of a module's `entries`, which is never freed | `ports/slean-lean/src/env/pack_read.rs` `listed` | `0d2d7901` |
| | `ports/slean-lean/src/env/module_data.rs` `each_entries` | `9b6e79f8` |
| `found`, by name and by number | `ports/slean-lean/src/env/module_data.rs` `ExtByName::new` | `9e97cb1b` |
| `Table.of` | `ports/slean-lean/src/env/module_data.rs` `Tables::of` | `7cfe7118` |
| `change`: `begins`, then `set!`; of the code's `is_listed`, then `set!` | `ports/slean-lean/src/env/module_data.rs` `Tables::begins` | `5021121a` |
| | `ports/slean-lean/src/env/module_data.rs` `Tables::is_listed` | `be563357` |
| | `ports/slean-lean/src/env/module_data.rs` `Tables::place` | `190fa871` |
| `atTheEnd` | `ports/slean-lean/src/env/module_data.rs` `Tables::into_states` | `8e23454b` |
| the import, of the modules' data | `ports/slean-lean/src/env/module_data.rs` `set_imported_entries_in` | `4b182861` |
| the import, of their code | `ports/slean-lean/src/env/module_data.rs` `set_imported_ir_entries_in` | `8f57e10e` |

What's taken for granted: a name has one number, and no other name has that (`Shares::change` gives one out under the lock of the name's place, and `GIVEN` never gives one twice); an object that's never freed has an address that no other one ever has.
-/

namespace EntriesGivenOut

/-! ## By a number instead of by a name -/

/-- The last of the extensions for which `is` holds, by its place (`mkExtNameMap`: a later one of a name takes the place of an earlier one). -/
def found {N : Type} (exts : List N) (is : N → Bool) : Option Nat := (exts.zipIdx.filter fun e => is e.1).getLast?.map (·.2)

/-- **What's found for a number is what's found for the name that it's of.** -/
theorem by_number {N : Type} [DecidableEq N] (number : N → Nat) (own : ∀ a b, number a = number b → a = b) (exts : List N) (n : N) :
    found exts (fun e => number e = number n) = found exts (fun e => e = n) := by
  unfold found
  congr 3; funext e
  by_cases h : e.1 = n
  · simp [h]
  · have : ¬ number e.1 = number n := fun same => h (own _ _ same)
    simp [h, this]

/-- The control: by a number that two names have one extension gets the other one's. -/
theorem with_one_number : ∃ (number : Bool → Nat) (exts : List Bool) (n : Bool), found exts (fun e => number e = number n) ≠ found exts (fun e => e = n) :=
  ⟨fun _ => 0, [true], false, by decide⟩

/-! ## In tables of their own instead of in the states -/

/-- An extension's state: the modules' rows, and all else. -/
structure State (R S : Type) where
  rows : R
  rest : S

variable {R S : Type}

/-- The states, and one change of some rows after the other: each of the state at a place (`modifyState`, which says something and changes nothing where there's no such place). -/
def inStates (states : Nat → State R S) (changes : List (Nat × (R → R))) : Nat → State R S :=
  changes.foldl (fun states c i => if i = c.1 then { states i with rows := c.2 (states i).rows } else states i) states

/-- The table of a place: what was put there, or at first the rows of the state. -/
def Table.of (states : Nat → State R S) (tables : Nat → Option R) (i : Nat) : R := (tables i).getD (states i).rows

/-- The same changes in tables, of which there's none at first. -/
def inTables (states : Nat → State R S) (changes : List (Nat × (R → R))) (tables : Nat → Option R) : Nat → Option R :=
  changes.foldl (fun tables c i => if i = c.1 then some (c.2 (Table.of states tables i)) else tables i) tables

/-- Each state that has a table gets it. -/
def atTheEnd (states : Nat → State R S) (tables : Nat → Option R) : Nat → State R S := fun i =>
  match tables i with
  | some rows => { states i with rows }
  | none => states i

theorem step_by_step (states : Nat → State R S) (changes : List (Nat × (R → R))) :
    ∀ tables, atTheEnd states (inTables states changes tables) = inStates (atTheEnd states tables) changes := by
  induction changes with
  | nil => intro _; rfl
  | cons c changes ih =>
    intro tables
    have first : (fun i => if i = c.1 then { atTheEnd states tables i with rows := c.2 (atTheEnd states tables i).rows } else atTheEnd states tables i) =
        atTheEnd states fun i => if i = c.1 then some (c.2 (Table.of states tables i)) else tables i := by
      funext i
      unfold atTheEnd Table.of
      by_cases h : i = c.1
      · simp only [h, ite_true]; cases tables c.1 <;> rfl
      · simp only [h, ite_false]
    show atTheEnd states (inTables states changes _) = inStates _ changes
    rw [ih, ← first]

/-- **The states are the same**, whichever rows are changed, in whichever order, and however often. -/
theorem the_same_states (states : Nat → State R S) (changes : List (Nat × (R → R))) : atTheEnd states (inTables states changes fun _ => none) = inStates states changes :=
  step_by_step states changes fun _ => none

end EntriesGivenOut

#print axioms EntriesGivenOut.by_number
#print axioms EntriesGivenOut.with_one_number
#print axioms EntriesGivenOut.the_same_states

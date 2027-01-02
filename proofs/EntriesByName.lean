import Lean.Data.Name
import Std.Data.TreeMap.Lemmas

/-!
# One entry of a table, found by its name in a pack and built alone (spec 017 FR59)

Many of Lean's tables have, for each module, an array of entries that's sorted by their names, and are asked for one name at a time, by `Array.binSearch`: a declaration's range, its compiled form, an
attribute's parameter, a structure, what a constant rests on. An import from a pack builds none of these arrays that nobody looks at (`StatesMadeWhenAsked.lean`). This file proves that who asks for
one name needs only the entry that has it: slean goes by the rows of the pack, takes the steps that Lean's search takes, builds the one entry that it comes to, and that's the one that Lean's search
gives of the whole array.

* `alone_is_there`: for every pack, every table of entries that have names, and every name: the same entry, and none where Lean finds none. **Sorted or not**: a module can have two entries of one
  name, or be made by a program that doesn't sort them, and then Lean finds whichever its steps come to.
* `has_name_is_right`: the same of whether there's one (`Array.binSearchContains`), which builds nothing at all.
* `hashes_once`: a search by the hashes of a table's names comes to the same place as one that compares the names in the file at each step. Each hash is read there when a search first comes to its place, and is kept from then on
  (`Kept.hashAt_is`).
* `asked_again`: what was found once is kept at its place in the table: the hash of the entry's name, the name and the entry, each put there once, by whichever thread was first. Who asks for a name comes to the same place as he would by the file alone, whatever was
  asked for before, by whom, and whatever is put there while he searches; and two names of one hash are told apart. `entry_is_there`: what's kept there is the entry that the file has there. `once_is_enough`: it's there from the first question on, and it's
  one object for good.
* `whole_is`: what's found alone is one of what somebody gets who asks for the whole array.
* `beside_is`: what's read in the file beside an entry's name, with nothing built, is what the entry has there. What a constant rests on is read so, since a program could write into what's built.
* `by_the_index`: a module's functions, which a file has by the hashes of their names, too. Where they stand in that order, each above the one before, whoever asks the file is told the place that the search comes to. That the entry there has
  the name is asked of the entry itself, so a file that says another place is told by it, and then the array is built and searched as Lean does.
* `Controls`: that it matters which steps are taken, that the order is asked before the index is, and that the hashes are right.

`Lean.Name.quickCmp`, `quickLt`, `Array.binSearch` and `binSearchContains` are Lean's own here, not copies.

## What it takes from the code

* **A row refers to earlier ones** (`str_earlier`, `num_earlier`, `value_earlier`): the readers of a pack refuse others (`RowsAsked.lean`).
* **The hashes are right** (`Hashed`): a file in the newer form has none, they're worked out from the names' parts; in a raw pack they're the words that its writer took from Lean's own names.
* **Each entry has a name** (`Named`), as its type says: it's a name itself, or begins with one, or with a structure that does (an LCNF `Decl` with its `Signature`). `Pack.nameOf` is all three, as
  `Named::name` is. An entry of another kind has no hash: a search that comes to one is told of the error, and then the array is built and searched as Lean does.
* `k`, what Lean's code looks for, is any value with the name (`(declName, default)`, a declaration made up of a name). The order looks at nothing else.
* An entry that's built alone is another object than the one in the whole array, made of the same rows: the same to a program but for its address (`ptrEq`). Who asks for it is always given the same one (`once_is_enough`), and it's built outside
  the count of heartbeats. In a process with native code the array lies in the file's region (spec 017 FR72): there the entry is the array's own, at the place of its row, and is made when somebody reads it
  (`proofs/PagesMadeWhenRead.lean`).

| here | in the code | as read |
|---|---|---|
| `steps`, `place` | `engines/slean-rt/src/containers/sorted.rs` `bin_search_at` | `fd10abb0` |
| `Pack.fields`: a table's entries, by its row | `engines/slean-pack/src/entries.rs` `Named::of` | `a8567f9e` |
| the same: the entry at a place | `engines/slean-pack/src/entries.rs` `Named::row` | `45363cc2` |
| `Pack.nameOf`, `Ref.isName` | `engines/slean-pack/src/entries.rs` `Named::name` | `3eb255f5` |
| `Pack.hashOf` | `engines/slean-pack/src/entries.rs` `Named::hash` | `eb1aa53d` |
| the same: an entry itself | `engines/slean-pack/src/entries.rs` `Named::entry` | `af259487` |
| `Pack.fields`: those of a table that waits | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::named` | `5ddbc410` |
| the same comparison: by the parts, where the hash is the same | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::parts` | `2deea5a2` |
| `Pack.cmp` | `ports/slean-lean/src/env/pack_read.rs` `cmp_name` | `6224437f` |
| `Kept`: at first with nothing at any place | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::places` | `7923238f` |
| `Kept.hashAt`: the hash that's kept, or else what the file says, which is put there; 0 says that nobody has read it, and one that is 0 is read each time | `engines/slean-rt/src/containers/sorted.rs` `Place::hash` | `010fd917` |
| the same: what the file says (`Pack.hashOf`) | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::hash` | `303b0744` |
| `Kept.order`: by the hash first, then by the name that's kept or in the file; `hashes_once`, `asked_again`: the place | `engines/slean-rt/src/containers/sorted.rs` `place_of` | `3e3662b5` |
| `by_the_index`, where they're a module's functions and in order: the entry at that place has the name (`same i = .eq`), or it's an error; else `asked_again`: the name in the file is `Deferred::parts`' | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::place_of` | `945f9e52` |
| `Put.entry`, `Put.name`: made of the rows (`Pack.val`), then put there; `entry_is_there`, `once_is_enough` | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::entry` | `a857f1ce` |
| the same: `Put.name` alone | `ports/slean-lean/src/env/pack_read/by_place.rs` `Deferred::has` | `0ad14c9a` |
| `Kept.put` of a name | `engines/slean-rt/src/containers/sorted.rs` `Place::name_is` | `c8bf18ff` |
| `Kept.put` of an entry | `engines/slean-rt/src/containers/sorted.rs` `Place::entry_is` | `07fa5828` |
| the same, of one that nobody has read | `engines/slean-rt/src/containers/sorted.rs` `Place::entry_at` | `abda58c3` |
| which record an array has, which stays | `ports/slean-lean/src/env/pack_read/by_place.rs` `deferred_at` | `b93249f8` |
| the same, where they wait | `ports/slean-lean/src/env/pack_read.rs` `deferred_entry` | `b9a8d048` |
| the same, or Lean's search where the entries are there | `ports/slean-lean/src/env/pack_read.rs` `module_entry` | `37524d8b` |
| the same: the search there, by the first field | `ports/slean-lean/src/env/pack_read.rs` `named_entry` | `013e8e91` |
| the same: what a pair has beside the name | `ports/slean-lean/src/env/pack_read.rs` `module_pair` | `e04e1ac1` |
| `beside_is`: what the file says beside a name, or Lean's search where there's no such file | `ports/slean-lean/src/env/pack_read.rs` `names_beside` | `569a10af` |
| the same: by the rows | `ports/slean-lean/src/env/pack_read.rs` `Deferred::names_beside` | `5816c2f1` |
| `has_name_is_right`, or the same search where the entries are there | `ports/slean-lean/src/env/pack_read.rs` `has_name` | `b5260765` |
| `alone_is_there`: the row at the place | `ports/slean-lean/src/env/pack_read.rs` `Deferred::row_of` | `78802606` |
| `by_the_index`: the place of the one that has the hash and then the name | `engines/slean-pack/src/index.rs` `function_among` | `ebf8aa05` |
| the same: whether they're in order | `engines/slean-pack/src/index.rs` `is_in_order` | `557f9f7d` |
| `by_the_index`: where they are in order there's one of the name or none; else each hash that's the name's is looked at | `ports/slean-lean/src/env/pack_read.rs` `count_named` | `6fdf81af` |
| the first entry, without a search: a number as the row has it (`Pack.val`), or else of the whole array | `ports/slean-lean/src/env/pack_read.rs` `first_entry` | `d9e763b6` |
-/

namespace EntriesByName
open Lean

/-! ## The steps of the search -/

/-- `bin_search_at`, from `lo` to `hi`: `order` says how the element at a place compares with the one that's looked for. -/
def steps (order : Nat → Ordering) (lo hi : Nat) : Option Nat :=
  let m := (lo + hi) / 2
  match order m with
  | .lt => if m < hi then steps order (m + 1) hi else none
  | .gt => if lo < m then steps order lo (m - 1) else none
  | .eq => some m
termination_by hi - lo
decreasing_by all_goals omega

/-- And over all `n` elements. -/
def place (order : Nat → Ordering) (n : Nat) : Option Nat :=
  if n = 0 then none else steps order 0 (n - 1)

/-- One step of Lean's function, by how the element in the middle compares. -/
theorem aux_step {α β : Type} (lt : α → α → Bool) (found : Option α → β) (as : Array α) (k : α) (order : Nat → Ordering)
    (less : ∀ i (h : i < as.size), order i = .lt ↔ lt as[i] k = true) (more : ∀ i (h : i < as.size), order i = .gt ↔ lt k as[i] = true)
    (lo : Fin (as.size + 1)) (hi : Fin as.size) (h : lo.1 ≤ hi.1) :
    Array.binSearchAux lt found as k lo hi h =
      match order ((lo.1 + hi.1) / 2) with
      | .lt => if h' : (lo.1 + hi.1) / 2 + 1 ≤ hi.1 then Array.binSearchAux lt found as k ⟨(lo.1 + hi.1) / 2 + 1, by omega⟩ hi h' else found none
      | .gt => if h' : (lo.1 + hi.1) / 2 = 0 ∨ (lo.1 + hi.1) / 2 - 1 < lo.1 then found none
          else Array.binSearchAux lt found as k lo ⟨(lo.1 + hi.1) / 2 - 1, by omega⟩ (by simp only; omega)
      | .eq => found (some (as[(lo.1 + hi.1) / 2]'(by omega))) := by
  have m_lt : (lo.1 + hi.1) / 2 < as.size := by omega
  have l := less _ m_lt
  have g := more _ m_lt
  rw [Array.binSearchAux]
  cases o : order ((lo.1 + hi.1) / 2) with
  | lt => simp only [l.1 o, ↓reduceIte]
  | gt =>
    have not_less : lt as[(lo.1 + hi.1) / 2] k = false := by
      cases e : lt as[(lo.1 + hi.1) / 2] k with
      | false => rfl
      | true => rw [l.2 e] at o; cases o
    simp only [not_less, Bool.false_eq_true, ↓reduceIte, g.1 o]
  | eq =>
    have not_less : lt as[(lo.1 + hi.1) / 2] k = false := by
      cases e : lt as[(lo.1 + hi.1) / 2] k with
      | false => rfl
      | true => rw [l.2 e] at o; cases o
    have not_more : lt k as[(lo.1 + hi.1) / 2] = false := by
      cases e : lt k as[(lo.1 + hi.1) / 2] with
      | false => rfl
      | true => rw [g.2 e] at o; cases o
    simp only [not_less, Bool.false_eq_true, ↓reduceIte, not_more]

theorem steps_is_aux {α β : Type} (lt : α → α → Bool) (found : Option α → β) (as : Array α) (k : α) (order : Nat → Ordering)
    (less : ∀ i (h : i < as.size), order i = .lt ↔ lt as[i] k = true) (more : ∀ i (h : i < as.size), order i = .gt ↔ lt k as[i] = true) :
    ∀ (n : Nat) (lo : Fin (as.size + 1)) (hi : Fin as.size) (h : lo.1 ≤ hi.1), hi.1 - lo.1 < n →
      Array.binSearchAux lt found as k lo hi h = found ((steps order lo hi).bind (as[·]?)) := by
  intro n
  induction n with
  | zero => intro lo hi h near; omega
  | succ n ih =>
    intro lo hi h near
    have m_lt : (lo.1 + hi.1) / 2 < as.size := by omega
    rw [aux_step lt found as k order less more, steps]
    -- (from Lean 4.37 on `steps`' `have` stays there, and `cases` wouldn't see what's in it)
    dsimp only
    cases order ((lo.1 + hi.1) / 2) with
    | lt =>
      by_cases c : (lo.1 + hi.1) / 2 < hi.1
      · have c' : (lo.1 + hi.1) / 2 + 1 ≤ hi.1 := c
        simp only [c, c', ↓reduceDIte, ↓reduceIte]
        exact ih _ _ _ (by simp only; omega)
      · have c' : ¬ (lo.1 + hi.1) / 2 + 1 ≤ hi.1 := by omega
        simp only [c, c', ↓reduceDIte, ↓reduceIte, Option.bind_none]
    | gt =>
      by_cases c : lo.1 < (lo.1 + hi.1) / 2
      · have c' : ¬ ((lo.1 + hi.1) / 2 = 0 ∨ (lo.1 + hi.1) / 2 - 1 < lo.1) := by omega
        simp only [c, c', ↓reduceDIte, ↓reduceIte]
        exact ih _ _ _ (by simp only; omega)
      · have c' : (lo.1 + hi.1) / 2 = 0 ∨ (lo.1 + hi.1) / 2 - 1 < lo.1 := by omega
        simp only [c, c', ↓reduceDIte, ↓reduceIte, Option.bind_none]
    | eq => simp only [Option.bind_some, Array.getElem?_eq_getElem m_lt]

/-- What's found is a place of the array. -/
theorem steps_below (order : Nat → Ordering) : ∀ (n lo hi : Nat), hi - lo < n → lo ≤ hi → ∀ m, steps order lo hi = some m → m ≤ hi := by
  intro n
  induction n with
  | zero => intro lo hi near; omega
  | succ n ih =>
    intro lo hi near le p e
    have m_le : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by omega
    rw [steps] at e
    generalize (lo + hi) / 2 = m at *
    cases o : order m with
    | lt =>
      by_cases c : m < hi
      · simp only [o, c, ↓reduceIte] at e; exact ih _ _ (by omega) (by omega) p e
      · simp only [o, c, ↓reduceIte, reduceCtorEq] at e
    | gt =>
      by_cases c : lo < m
      · simp only [o, c, ↓reduceIte] at e
        have := ih _ _ (by omega) (by omega) p e
        omega
      · simp only [o, c, ↓reduceIte, reduceCtorEq] at e
    | eq => simp only [o, Option.some.injEq] at e; omega

/-- **Theorem.** For any array, sorted or not: the place that slean finds has the element that `Array.binSearch` gives, and it finds none where that gives none. -/
theorem place_is_binSearch {α : Type} (lt : α → α → Bool) (as : Array α) (k : α) (order : Nat → Ordering)
    (less : ∀ i (h : i < as.size), order i = .lt ↔ lt as[i] k = true) (more : ∀ i (h : i < as.size), order i = .gt ↔ lt k as[i] = true) :
    (place order as.size).bind (as[·]?) = as.binSearch k lt := by
  unfold Array.binSearch place
  by_cases none_there : as.size = 0
  · simp [none_there]
  · have pos : 0 < as.size := by omega
    have last : as.size - 1 < as.size := by omega
    simp only [none_there, ↓reduceIte, pos, ↓reduceDIte, last, Nat.zero_le]
    rw [steps_is_aux lt id as k order less more as.size _ _ _ (by simp only; omega)]
    rfl

/-- The same for `Array.binSearchContains`. -/
theorem place_is_contains {α : Type} (lt : α → α → Bool) (as : Array α) (k : α) (order : Nat → Ordering)
    (less : ∀ i (h : i < as.size), order i = .lt ↔ lt as[i] k = true) (more : ∀ i (h : i < as.size), order i = .gt ↔ lt k as[i] = true) :
    (place order as.size).isSome = as.binSearchContains k lt := by
  unfold Array.binSearchContains place
  by_cases none_there : as.size = 0
  · simp [none_there]
  · have pos : 0 < as.size := by omega
    have last : as.size - 1 < as.size := by omega
    simp only [none_there, ↓reduceIte, pos, ↓reduceDIte, last, Nat.zero_le]
    rw [steps_is_aux lt Option.isSome as k order less more as.size _ _ _ (by simp only; omega)]
    have below := steps_below order as.size 0 (as.size - 1) (by omega) (by omega)
    cases found : steps order 0 (as.size - 1) with
    | none => rfl
    | some m =>
      have : m < as.size := by have := below m found; omega
      simp only [Option.bind_some, Array.getElem?_eq_getElem this, Option.isSome_some]

/-! ## Rows -/

/-- A name's row in a pack: its last part, and the row of what's before that. -/
inductive NameRow
  | anonymous
  | str (before : Nat) (s : String)
  | num (before : Nat) (n : Nat)

/-- What a value's field refers to: a name's row, no name (`Name.anonymous` is a number there), another value's row, or something else that a pack has (a number, a text, a term). -/
inductive Ref (O : Type)
  | name (r : Nat)
  | anonymous
  | value (r : Nat)
  | other (x : O)

/-- What Lean's code has for it. -/
inductive Val (O : Type)
  | name (n : Name)
  | value (fields : List (Val O))
  | other (x : O)

/-- A pack: the rows of its names, with their hashes, and those of its values. A row refers to earlier ones. -/
structure Pack (O : Type) where
  nameRow : Nat → NameRow
  hash : Nat → UInt64
  fields : Nat → List (Ref O)
  str_earlier : ∀ {r b s}, nameRow r = .str b s → b < r
  num_earlier : ∀ {r b n}, nameRow r = .num b n → b < r
  value_earlier : ∀ {r v}, .value v ∈ fields r → v < r

variable {O : Type}

/-- The name that a row stands for. -/
def Pack.name (p : Pack O) (r : Nat) : Name :=
  match h : p.nameRow r with
  | .anonymous => .anonymous
  | .str b s => have := p.str_earlier h; .str (p.name b) s
  | .num b n => have := p.num_earlier h; .num (p.name b) n
termination_by r

/-- The value that a row stands for: all of it, as it is once it's built. -/
def Pack.value (p : Pack O) (r : Nat) : Val O :=
  .value ((p.fields r).attach.map fun f =>
    match h : f.1 with
    | .name n => .name (p.name n)
    | .anonymous => .name .anonymous
    | .value v => have := p.value_earlier (h ▸ f.2); p.value v
    | .other x => .other x)
termination_by r

/-- What a field stands for. -/
def Pack.val (p : Pack O) : Ref O → Val O
  | .name n => .name (p.name n)
  | .anonymous => .name .anonymous
  | .value v => p.value v
  | .other x => .other x

theorem Pack.value_eq (p : Pack O) (r : Nat) : p.value r = .value ((p.fields r).map p.val) := by
  rw [Pack.value]
  congr 1
  refine Eq.trans (List.map_congr_left fun f _ => ?_) (List.attach_map_val (f := p.val))
  obtain ⟨f, m⟩ := f
  cases f <;> rfl

theorem Pack.name_of_anonymous {p : Pack O} {r : Nat} (h : p.nameRow r = .anonymous) : p.name r = .anonymous := by
  rw [Pack.name]; split <;> simp_all

theorem Pack.name_of_str {p : Pack O} {r b : Nat} {s : String} (h : p.nameRow r = .str b s) : p.name r = .str (p.name b) s := by
  rw [Pack.name]; split <;> simp_all

theorem Pack.name_of_num {p : Pack O} {r b n : Nat} (h : p.nameRow r = .num b n) : p.name r = .num (p.name b) n := by
  rw [Pack.name]; split <;> simp_all

/-- `cmp_name`: how the name of row `r` compares with one of Lean's, part by part from the last one. No name is built for it. -/
def Pack.cmp (p : Pack O) (r : Nat) : Name → Ordering
  | .anonymous => match p.nameRow r with
    | .anonymous => .eq
    | _ => .gt
  | .str b' s' => match p.nameRow r with
    | .anonymous => .lt
    | .num .. => .lt
    | .str b s => match compare s s' with
      | .eq => p.cmp b b'
      | o => o
  | .num b' n' => match p.nameRow r with
    | .anonymous => .lt
    | .str .. => .gt
    | .num b n => match compare n n' with
      | .eq => p.cmp b b'
      | o => o

theorem Pack.cmp_is (p : Pack O) (m : Name) : ∀ r, p.cmp r m = (p.name r).quickCmpAux m := by
  induction m with
  | anonymous =>
    intro r
    cases h : p.nameRow r with
    | anonymous => simp [Pack.cmp, h, Pack.name_of_anonymous h, Name.quickCmpAux]
    | str b s => simp [Pack.cmp, h, Pack.name_of_str h, Name.quickCmpAux]
    | num b n => simp [Pack.cmp, h, Pack.name_of_num h, Name.quickCmpAux]
  | str b' s' ih =>
    intro r
    cases h : p.nameRow r with
    | anonymous => simp [Pack.cmp, h, Pack.name_of_anonymous h, Name.quickCmpAux]
    | str b s =>
      simp only [Pack.cmp, h, Pack.name_of_str h, Name.quickCmpAux, ih]
      cases compare s s' <;> rfl
    | num b n => simp [Pack.cmp, h, Pack.name_of_num h, Name.quickCmpAux]
  | num b' n' ih =>
    intro r
    cases h : p.nameRow r with
    | anonymous => simp [Pack.cmp, h, Pack.name_of_anonymous h, Name.quickCmpAux]
    | str b s => simp [Pack.cmp, h, Pack.name_of_str h, Name.quickCmpAux]
    | num b n =>
      simp only [Pack.cmp, h, Pack.name_of_num h, Name.quickCmpAux, ih]
      cases compare n n' <;> rfl

/-- Lean's comparison the other way round. -/
theorem aux_swap : ∀ a b : Name, a.quickCmpAux b = (b.quickCmpAux a).swap := by
  intro a
  induction a with
  | anonymous => intro b; cases b <;> simp [Name.quickCmpAux]
  | str p s ih =>
    intro b
    cases b with
    | anonymous => simp [Name.quickCmpAux]
    | num => simp [Name.quickCmpAux]
    | str p' s' =>
      simp only [Name.quickCmpAux]
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := s) (b := s'), ih p']
      cases compare s' s <;> rfl
  | num p n ih =>
    intro b
    cases b with
    | anonymous => simp [Name.quickCmpAux]
    | str => simp [Name.quickCmpAux]
    | num p' n' =>
      simp only [Name.quickCmpAux]
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := n) (b := n'), ih p']
      cases compare n' n <;> rfl

theorem quickCmp_swap (a b : Name) : a.quickCmp b = (b.quickCmp a).swap := by
  unfold Name.quickCmp
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a.hash) (b := b.hash), aux_swap a b]
  cases compare b.hash a.hash <;> rfl


/-! ## One entry -/

/-- What a value begins with; anything else is itself. -/
def Pack.down (p : Pack O) : Ref O → Option (Ref O)
  | .value v => (p.fields v).head?
  | r => some r

/-- A reference, if it's to a name. -/
def Ref.isName : Ref O → Option (Ref O)
  | .name n => some (.name n)
  | .anonymous => some .anonymous
  | _ => none

/-- `Named::name`: the name that an entry goes by, found among the rows: the entry itself, its first field, or that one's first field. -/
def Pack.nameOf (p : Pack O) (e : Ref O) : Option (Ref O) := ((p.down e).bind p.down).bind Ref.isName

/-- The same of what Lean's code has. -/
def Val.down : Val O → Option (Val O)
  | .value fields => fields.head?
  | v => some v

def Val.isName : Val O → Option Name
  | .name n => some n
  | _ => none

/-- The name that a table's order goes by. -/
def Val.nameOf (e : Val O) : Option Name := (e.down.bind Val.down).bind Val.isName

/-- `Named::hash` and `Deferred::parts`: how the name of an entry compares with the one that's asked for, by the hashes that the pack has, and by the parts where these are the same. -/
def Pack.against (p : Pack O) (asked : Name) : Ref O → Ordering
  | .name n => match compare (p.hash n) asked.hash with
    | .eq => p.cmp n asked
    | o => o
  | _ => Name.quickCmp .anonymous asked

/-- The pack has the right hash of each name. -/
def Pack.Hashed (p : Pack O) : Prop := ∀ r, p.hash r = (p.name r).hash

theorem Pack.against_is (p : Pack O) (right : p.Hashed) (asked : Name) (e : Ref O) (n : Name) (h : p.val e = .name n) : p.against asked e = n.quickCmp asked := by
  cases e with
  | name r =>
    simp only [Pack.val, Val.name.injEq] at h
    subst h
    simp only [Pack.against, right r, Pack.cmp_is, Name.quickCmp]
    cases compare (p.name r).hash asked.hash <;> rfl
  | anonymous =>
    simp only [Pack.val, Val.name.injEq] at h
    subst h; rfl
  | value v => simp only [Pack.val, Pack.value_eq, reduceCtorEq] at h
  | other x => simp only [Pack.val, reduceCtorEq] at h

theorem Pack.down_is (p : Pack O) (e : Ref O) : (p.val e).down = (p.down e).map p.val := by
  cases e with
  | value v => simp only [Pack.val, Pack.value_eq, Val.down, Pack.down, List.head?_map]
  | name | anonymous | other => rfl

theorem Ref.isName_is (p : Pack O) (e r : Ref O) (h : e.isName = some r) : ∃ n, p.val r = .name n ∧ (p.val e).isName = some n := by
  cases e with
  | name n => cases h; exact ⟨_, rfl, rfl⟩
  | anonymous => cases h; exact ⟨_, rfl, rfl⟩
  | value v => cases h
  | other x => cases h

/-- The name that's found among the rows is the one that Lean's code finds in the entry. -/
theorem Pack.nameOf_is (p : Pack O) (e r : Ref O) (h : p.nameOf e = some r) : ∃ n, p.val r = .name n ∧ (p.val e).nameOf = some n := by
  simp only [Pack.nameOf, Option.bind_eq_some_iff] at h
  obtain ⟨y, ⟨x, hx, hy⟩, hr⟩ := h
  obtain ⟨n, a, b⟩ := y.isName_is p r hr
  refine ⟨n, a, ?_⟩
  simp only [Val.nameOf, Pack.down_is, hx, Option.map_some, Option.bind_some, hy, b]

/-- By what Lean's code searches such a table: the names of its entries (`fun a b => Name.quickLt a.1 b.1`, `Name.quickLt` where the entries are names). -/
def less (a b : Val O) : Bool :=
  match a.nameOf, b.nameOf with
  | some m, some n => m.quickLt n
  | _, _ => false

/-- The entries of a table, as they are once all of them are built. -/
def Pack.whole (p : Pack O) (table : Nat) : Array (Val O) := ((p.fields table).map p.val).toArray

/-- How the entry at place `i` compares, by the rows. -/
def Pack.order (p : Pack O) (table : Nat) (asked : Name) (i : Nat) : Ordering :=
  match (p.fields table)[i]?.bind p.nameOf with
  | some r => p.against asked r
  | none => .eq

/-- Each entry of the table has a name. (A search that comes to one without says so, and all entries are built and searched as Lean does.) -/
def Pack.Named (p : Pack O) (table : Nat) : Prop := ∀ e ∈ p.fields table, ∃ r, p.nameOf e = some r

theorem Pack.order_is (p : Pack O) (right : p.Hashed) (table : Nat) (named : p.Named table) (asked : Name) (i : Nat) (h : i < (p.whole table).size) :
    ∃ n, (p.whole table)[i].nameOf = some n ∧ p.order table asked i = n.quickCmp asked := by
  have h' : i < (p.fields table).length := by simpa [Pack.whole] using h
  obtain ⟨r, hr⟩ := named _ (List.getElem_mem h')
  obtain ⟨n, a, b⟩ := p.nameOf_is _ r hr
  refine ⟨n, ?_, ?_⟩
  · simpa [Pack.whole] using b
  · simp only [Pack.order, List.getElem?_eq_getElem h', Option.bind_some, hr]
    exact p.against_is right asked r n a

theorem Pack.order_less (p : Pack O) (right : p.Hashed) (table : Nat) (named : p.Named table) (asked : Name) (k : Val O) (is : k.nameOf = some asked) :
    (∀ i (h : i < (p.whole table).size), p.order table asked i = .lt ↔ less (p.whole table)[i] k = true) ∧
    (∀ i (h : i < (p.whole table).size), p.order table asked i = .gt ↔ less k (p.whole table)[i] = true) := by
  constructor <;> intro i h <;> obtain ⟨n, a, b⟩ := p.order_is right table named asked i h
  · simp [less, a, is, b, Name.quickLt]
  · rw [b, quickCmp_swap n asked]
    simp only [less, a, is, Name.quickLt]
    cases asked.quickCmp n <;> decide

/-- **Theorem.** Of a table that nobody has built: the entry at the place that slean finds by the rows, built alone, is the one that Lean's `Array.binSearch` gives of the whole table, and there's none where that
gives none. For any table whose entries have names, whether it's sorted or not, and for any `k` with the name that's asked for (Lean's code makes one, with a default for the rest). -/
theorem alone_is_there (p : Pack O) (right : p.Hashed) (table : Nat) (named : p.Named table) (asked : Name) (k : Val O) (is : k.nameOf = some asked) :
    ((place (p.order table asked) (p.fields table).length).bind fun i => (p.fields table)[i]?.map p.val) = (p.whole table).binSearch k less := by
  obtain ⟨l, m⟩ := p.order_less right table named asked k is
  rw [← place_is_binSearch less (p.whole table) k (p.order table asked) l m]
  simp only [Pack.whole, List.size_toArray, List.length_map, List.getElem?_toArray, List.getElem?_map]

/-- **Theorem.** And whether there's one of the name is what `Array.binSearchContains` says. -/
theorem has_name_is_right (p : Pack O) (right : p.Hashed) (table : Nat) (named : p.Named table) (asked : Name) (k : Val O) (is : k.nameOf = some asked) :
    (place (p.order table asked) (p.fields table).length).isSome = (p.whole table).binSearchContains k less := by
  obtain ⟨l, m⟩ := p.order_less right table named asked k is
  rw [← place_is_contains less (p.whole table) k (p.order table asked) l m]
  simp only [Pack.whole, List.size_toArray, List.length_map]

/-! ## The hashes, read once -/

/-- Where two orders say the same of all places up to `hi`, the search finds the same. -/
theorem steps_same (one two : Nat → Ordering) : ∀ (n lo hi : Nat), hi - lo < n → lo ≤ hi → (∀ i, i ≤ hi → one i = two i) → steps one lo hi = steps two lo hi := by
  intro n
  induction n with
  | zero => intro lo hi near; omega
  | succ n ih =>
    intro lo hi near le same
    have m_le : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by omega
    rw [steps.eq_def one lo hi, steps.eq_def two lo hi]
    generalize (lo + hi) / 2 = m at *
    simp only [same m m_le.2]
    cases two m with
    | lt =>
      by_cases c : m < hi
      · simp only [c, ↓reduceIte]; exact ih _ _ (by omega) (by omega) same
      · simp only [c, ↓reduceIte]
    | gt =>
      by_cases c : lo < m
      · simp only [c, ↓reduceIte]; exact ih _ _ (by omega) (by omega) fun i h => same i (by omega)
      · simp only [c, ↓reduceIte]
    | eq => rfl

/-- `Named::hash`: the hash of the name that an entry goes by, as it's read in the file. -/
def Pack.hashOf (p : Pack O) (e : Ref O) : UInt64 :=
  match p.nameOf e with
  | some (.name n) => p.hash n
  | _ => Name.anonymous.hash

/-- Those of all entries of a table, in their order. -/
def Pack.hashes (p : Pack O) (table : Nat) : Array UInt64 := ((p.fields table).map p.hashOf).toArray

/-- The comparison by such hashes: only where one is the hash of the name that's asked for, the entry's name is read in the file, part by part. -/
def Pack.byHashes (p : Pack O) (hashes : Array UInt64) (table : Nat) (asked : Name) (i : Nat) : Ordering :=
  match compare (hashes[i]?.getD 0) asked.hash with
  | .eq => match (p.fields table)[i]?.bind p.nameOf with
    | some (.name n) => p.cmp n asked
    | _ => Name.quickCmp .anonymous asked
  | o => o

/-- Each entry compares as it does by the rows. -/
theorem Pack.byHashes_is (p : Pack O) (table : Nat) (named : p.Named table) (asked : Name) (i : Nat) (h : i < (p.fields table).length) :
    p.byHashes (p.hashes table) table asked i = p.order table asked i := by
  obtain ⟨r, hr⟩ := named _ (List.getElem_mem h)
  have kind : r.isName = some r := by
    have := hr
    simp only [Pack.nameOf, Option.bind_eq_some_iff] at this
    obtain ⟨y, _, hy⟩ := this
    cases y <;> cases hy <;> rfl
  have its : (p.hashes table)[i]?.getD 0 = p.hashOf (p.fields table)[i] := by
    simp only [Pack.hashes, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  simp only [Pack.byHashes, Pack.order, its, Pack.hashOf, List.getElem?_eq_getElem h, Option.bind_some, hr]
  cases r with
  | name n => rfl
  | anonymous =>
    simp only [Pack.against, Name.quickCmp]
    cases compare Name.anonymous.hash asked.hash <;> rfl
  | value v => cases kind
  | other x => cases kind

/-- **Theorem.** The search by the hashes comes to the same place as the one that compares the names in the file at each step, for every name, whether the table is sorted or not. So
`alone_is_there` and `has_name_is_right` say what it finds. -/
theorem hashes_once (p : Pack O) (table : Nat) (named : p.Named table) (asked : Name) :
    place (p.byHashes (p.hashes table) table asked) (p.hashes table).size = place (p.order table asked) (p.fields table).length := by
  have size : (p.hashes table).size = (p.fields table).length := by simp only [Pack.hashes, List.size_toArray, List.length_map]
  rw [size]
  unfold place
  by_cases none_there : (p.fields table).length = 0
  · simp only [none_there, ↓reduceIte]
  · simp only [none_there, ↓reduceIte]
    exact steps_same _ _ _ 0 _ (Nat.lt_succ_self _) (by omega) fun i h => p.byHashes_is table named asked i (by omega)

/-! ## What was asked for before -/

/-- What's kept of a table's entries, each at its place there (`Place`): the hash of its name, since a search came by, where 0 says that nobody has read it; and since somebody asked for it, the name that it goes by, and the entry
itself, built alone. Of that also which object it is. -/
structure Kept (O : Type) where
  hash : Nat → UInt64 := fun _ => 0
  name : Nat → Option Name := fun _ => none
  entry : Nat → Option (Val O × Nat) := fun _ => none

/-- What a thread puts there: the hash at a place, the name, or the entry as the object `o`, made of what the file has there. -/
inductive Put
  | hash (i : Nat)
  | name (i : Nat)
  | entry (i o : Nat)

/-- What the file has at a place. -/
def Pack.there (p : Pack O) (table i : Nat) : Option (Val O) := (p.fields table)[i]?.map p.val

/-- The hash: a word that's written. The other two (`PersistentCell::set`): it's there from then on, unless there was something before: then that stays. -/
def Kept.put (k : Kept O) (p : Pack O) (table : Nat) : Put → Kept O
  | .hash i => { k with hash := fun j => if j = i then (p.hashes table)[j]?.getD 0 else k.hash j }
  | .name i => { k with name := fun j => if j = i then (k.name j).or ((p.there table j).bind Val.nameOf) else k.name j }
  | .entry i o => { k with entry := fun j => if j = i then (k.entry j).or ((p.there table j).map (·, o)) else k.entry j }

/-- What's there once threads have put these there, the last one first, whoever they were and whatever they were asked for. -/
def Kept.after (p : Pack O) (table : Nat) : List Put → Kept O
  | [] => {}
  | one :: before => (Kept.after p table before).put p table one

/-- Whatever is there is what the file has. -/
theorem Kept.after_right (p : Pack O) (table : Nat) : ∀ (puts : List Put),
    (∀ i, (Kept.after p table puts).hash i = 0 ∨ (Kept.after p table puts).hash i = (p.hashes table)[i]?.getD 0) ∧
    (∀ i n, (Kept.after p table puts).name i = some n → (p.there table i).bind Val.nameOf = some n) ∧
    (∀ i v o, (Kept.after p table puts).entry i = some (v, o) → p.there table i = some v) := by
  intro puts
  induction puts with
  | nil =>
    refine ⟨fun i => .inl rfl, ?_, ?_⟩
    · intro i n h; cases h
    · intro i v o h; cases h
  | cons one before ih =>
    obtain ⟨hashes, names, entries⟩ := ih
    cases one with
    | hash at_ =>
      refine ⟨fun i => ?_, names, entries⟩
      simp only [Kept.after, Kept.put]
      split
      · exact .inr rfl
      · exact hashes i
    | name at_ =>
      refine ⟨hashes, fun i n h => ?_, entries⟩
      simp only [Kept.after, Kept.put] at h
      split at h
      · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
        · exact names i n h
        · exact h
      · exact names i n h
    | entry at_ o' =>
      refine ⟨hashes, names, fun i v o h => ?_⟩
      simp only [Kept.after, Kept.put] at h
      split at h
      · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
        · exact entries i v o h
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨w, there, same, _⟩ := h
          rw [there, same]
      · exact entries i v o h

/-- `Place::hash`: the hash that's kept at a place, or else what the file says. -/
def Kept.hashAt (k : Kept O) (p : Pack O) (table i : Nat) : UInt64 :=
  if k.hash i = 0 then (p.hashes table)[i]?.getD 0 else k.hash i

/-- **Theorem.** It's what the file says, whoever has put what there. -/
theorem Kept.hashAt_is (p : Pack O) (table : Nat) (puts : List Put) (i : Nat) : (Kept.after p table puts).hashAt p table i = (p.hashes table)[i]?.getD 0 := by
  unfold Kept.hashAt
  split
  · rfl
  · rename_i there
    exact ((Kept.after_right p table puts).1 i).resolve_left there

/-- The comparison in `sorted::place_of`: by the hashes, and where one is the hash of the name that's asked for, by the name that's kept at that place, or in the file as `Pack.byHashes` does. -/
def Kept.order (k : Kept O) (p : Pack O) (table : Nat) (asked : Name) (i : Nat) : Ordering :=
  match compare (k.hashAt p table i) asked.hash with
  | .eq => match k.name i with
    | some n => n.quickCmp asked
    | none => p.byHashes (p.hashes table) table asked i
  | o => o

theorem Kept.order_is (p : Pack O) (right : p.Hashed) (table : Nat) (named : p.Named table) (puts : List Put) (asked : Name) (i : Nat) (h : i < (p.fields table).length) :
    (Kept.after p table puts).order p table asked i = p.order table asked i := by
  have by_hashes := p.byHashes_is table named asked i h
  rw [Kept.order, Kept.hashAt_is]
  cases c : compare ((p.hashes table)[i]?.getD 0) asked.hash with
  | lt => rw [← by_hashes, Pack.byHashes, c]
  | gt => rw [← by_hashes, Pack.byHashes, c]
  | eq =>
    cases there : (Kept.after p table puts).name i with
    | none => exact by_hashes
    | some n =>
      have size : i < (p.whole table).size := by simpa [Pack.whole] using h
      obtain ⟨n', its, order⟩ := p.order_is right table named asked i size
      have found := (Kept.after_right p table puts).2.1 i n there
      simp only [Pack.there, List.getElem?_eq_getElem h, Option.map_some, Option.bind_some] at found
      have same : (p.whole table)[i] = p.val (p.fields table)[i] := by simp [Pack.whole]
      rw [same, found, Option.some.injEq] at its
      simp only [order, its]

/-- **Theorem.** `Deferred::entry`, `Deferred::has`: who asks for a name comes to the place that the search by the rows comes to, whatever was asked for before, by which names, and in which order: also where other threads put something there
while he searches, so that he finds more at one step than he would have found at the last one (`meanwhile`: what's there when he looks at each place). So `alone_is_there` and `has_name_is_right` say what he finds. Two names of one hash are told
apart, since the names are compared. -/
theorem asked_again (p : Pack O) (right : p.Hashed) (table : Nat) (named : p.Named table) (asked : Name) (meanwhile : Nat → List Put) :
    place (fun i => (Kept.after p table (meanwhile i)).order p table asked i) (p.fields table).length = place (p.order table asked) (p.fields table).length := by
  unfold place
  by_cases none_there : (p.fields table).length = 0
  · simp only [none_there, ↓reduceIte]
  · simp only [none_there, ↓reduceIte]
    exact steps_same _ _ _ 0 _ (Nat.lt_succ_self _) (by omega) fun i h => Kept.order_is p right table named (meanwhile i) asked i (by omega)

/-- **Theorem.** And what he's given of that place is the entry: the one that's kept there, or the one that he has just put there. -/
theorem entry_is_there (p : Pack O) (table : Nat) (puts : List Put) (i : Nat) (v : Val O) (o : Nat) (kept : (Kept.after p table puts).entry i = some (v, o)) :
    (p.whole table)[i]? = some v := by
  have := (Kept.after_right p table puts).2.2 i v o kept
  simpa only [Pack.whole, Pack.there, List.getElem?_toArray, List.getElem?_map] using this

/-- **Theorem.** An entry is there from the first question on, and it's one object for good: whoever asks for it afterwards, by whatever name object, is given the same one. -/
theorem once_is_enough (p : Pack O) (table : Nat) (before : List Put) (i o : Nat) (h : i < (p.fields table).length) :
    ∃ its, ∀ after : List Put, (Kept.after p table (after ++ .entry i o :: before)).entry i = some its := by
  have first : ∃ its, (Kept.after p table (.entry i o :: before)).entry i = some its := by
    simp only [Kept.after, Kept.put, ↓reduceIte, Pack.there, List.getElem?_eq_getElem h, Option.map_some]
    cases (Kept.after p table before).entry i with
    | none => exact ⟨_, rfl⟩
    | some its => exact ⟨its, rfl⟩
  obtain ⟨its, first⟩ := first
  refine ⟨its, fun after => ?_⟩
  induction after with
  | nil => exact first
  | cons one after ih =>
    cases one with
    | hash j => exact ih
    | name j => exact ih
    | entry j o' =>
      simp only [List.cons_append, Kept.after, Kept.put, ih]
      split <;> rfl

/-- `built`: the table whole, for whoever asks for it. So what's found alone is one of what he gets then. -/
theorem whole_is (p : Pack O) (table : Nat) : p.value table = .value (p.whole table).toList := by
  simp only [Pack.whole, Pack.value_eq]

/-- `Deferred::names_beside`: an entry's second field, read from its rows alone. -/
theorem beside_is (p : Pack O) (entry its : Nat) (name : Ref O) (h : p.fields entry = [name, .value its]) :
    p.value entry = .value [p.val name, .value ((p.fields its).map p.val)] := by
  rw [Pack.value_eq, h]
  simp only [List.map_cons, List.map_nil, Pack.val, Pack.value_eq]

/-! ## A module's functions, by the index of its file -/

/-- Where an element compares as equal, those before it as less and those behind it as more, the search finds that one. -/
theorem steps_finds (order : Nat → Ordering) (i : Nat) (its : order i = .eq) (before : ∀ j, j < i → order j = .lt) :
    ∀ (n lo hi : Nat), hi - lo < n → lo ≤ i → i ≤ hi → (∀ j, i < j → j ≤ hi → order j = .gt) → steps order lo hi = some i := by
  intro n
  induction n with
  | zero => intro lo hi near; omega
  | succ n ih =>
    intro lo hi near le last behind
    rw [steps]
    have m_le : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by omega
    generalize (lo + hi) / 2 = m at *
    rcases Nat.lt_trichotomy m i with c | c | c
    · have : m < hi := by omega
      simp only [before m c, this, ↓reduceIte]
      exact ih _ _ (by omega) (by omega) last behind
    · subst c; simp only [its]
    · have : lo < m := by omega
      simp only [behind m c m_le.2, this, ↓reduceIte]
      exact ih _ _ (by omega) le (by omega) fun j a b => behind j a (by omega)

/-- What's found compares as equal. -/
theorem steps_equal (order : Nat → Ordering) : ∀ (n lo hi m : Nat), hi - lo < n → lo ≤ hi → steps order lo hi = some m → order m = .eq := by
  intro n
  induction n with
  | zero => intro lo hi m near; omega
  | succ n ih =>
    intro lo hi p near le e
    have m_le : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by omega
    rw [steps] at e
    generalize (lo + hi) / 2 = m at *
    cases o : order m with
    | lt =>
      by_cases c : m < hi
      · simp only [o, c, ↓reduceIte] at e; exact ih _ _ p (by omega) (by omega) e
      · simp only [o, c, ↓reduceIte, reduceCtorEq] at e
    | gt =>
      by_cases c : lo < m
      · simp only [o, c, ↓reduceIte] at e; exact ih _ _ p (by omega) (by omega) e
      · simp only [o, c, ↓reduceIte, reduceCtorEq] at e
    | eq => simp only [o, Option.some.injEq] at e; subst e; exact o

/-- **Theorem.** Where a module's functions stand in the order of their names' hashes, each above the one before (`is_in_order`), the only one of the name that's asked for is the one that the search by halves finds: so whoever asks
the file's index for it, by that hash and then by the name, finds the same, and none where that finds none. -/
theorem by_the_index (hash : Nat → UInt64) (same : Nat → Ordering) (key : UInt64) (n : Nat) (rises : ∀ i j, i < j → j < n → hash i < hash j) (i : Nat) :
    let order := fun j => match compare (hash j) key with
      | .eq => same j
      | o => o
    (place order n = some i) ↔ (i < n ∧ hash i = key ∧ same i = .eq) := by
  intro order
  have less_is : ∀ a b : UInt64, a < b → compare a b = .lt := fun a b h => by simp only [compare, compareOfLessAndEq, h, ↓reduceIte]
  have more_is : ∀ a b : UInt64, b < a → compare a b = .gt := fun a b h => by
    have not_less : ¬ a < b := fun c => absurd (UInt64.lt_iff_toNat_lt.1 h) (by have := UInt64.lt_iff_toNat_lt.1 c; omega)
    have other : ¬ a = b := fun c => by subst c; exact not_less h
    simp only [compare, compareOfLessAndEq, not_less, other, ↓reduceIte]
  have equal_is : ∀ a b : UInt64, compare a b = .eq → a = b := fun a b h => by
    simp only [compare, compareOfLessAndEq] at h
    split at h
    · cases h
    · split at h
      · assumption
      · cases h
  have order_equal : ∀ j, order j = .eq → hash j = key ∧ same j = .eq := by
    intro j h
    simp only [order] at h
    cases c : compare (hash j) key with
    | lt => simp only [c, reduceCtorEq] at h
    | gt => simp only [c, reduceCtorEq] at h
    | eq => simp only [c] at h; exact ⟨equal_is _ _ c, h⟩
  unfold place
  by_cases none_there : n = 0
  · simp only [none_there, ↓reduceIte, reduceCtorEq, Nat.not_lt_zero, false_and]
  · simp only [none_there, ↓reduceIte]
    constructor
    · intro h
      have below := steps_below order n 0 (n - 1) (by omega) (by omega) i h
      exact ⟨by omega, order_equal i (steps_equal order n 0 (n - 1) i (by omega) (by omega) h)⟩
    · rintro ⟨small, is, eq⟩
      have refl : ∀ a : UInt64, compare a a = .eq := fun a => by
        have not_less : ¬ a < a := fun c => by have := UInt64.lt_iff_toNat_lt.1 c; omega
        simp only [compare, compareOfLessAndEq, not_less, ↓reduceIte]
      refine steps_finds order i ?_ ?_ n 0 (n - 1) (by omega) (by omega) (by omega) ?_
      · simp only [order, is, refl, eq]
      · intro j lt
        have := less_is _ _ (is ▸ rises j i lt small)
        simp only [order, this]
      · intro j gt last
        have := more_is _ _ (is ▸ rises i j gt (by omega))
        simp only [order, this]

/-! ## Controls: what would be wrong -/

namespace Controls

/-- In a table that isn't sorted Lean's search misses what's there, and so does slean's: here `5` isn't found among `7, 9, 5`. Whoever went through all of them would find it. -/
example : (#[7, 9, 5].binSearch 5 fun a b : Nat => decide (a < b)) = none ∧ place (fun i => compare (#[7, 9, 5][i]?.getD 0) 5) 3 = none := by decide +kernel

/-- Of two that compare as equal the search takes the one that it comes to first, neither always the first nor always the last: here the second of three. -/
example : place (fun i => compare (#[5, 5, 5][i]?.getD 0) 5) 3 = some 1 := by decide +kernel

/-- Two names have one hash: `a.17` and `a.18446744073709551616`. Who went by the hash alone would give the entry of the one to who asks for the other. -/
example : (Name.num (.str .anonymous "a") 17).hash = (Name.num (.str .anonymous "a") 18446744073709551616).hash := rfl

/-- A table with an entry of the first of these names, whose hash is the one that both have. -/
def one : Pack Unit where
  nameRow := fun r => if r = 0 then .anonymous else if r = 1 then .str 0 "a" else .num 1 17
  hash := fun _ => (Name.num (.str .anonymous "a") 17).hash
  fields := fun r => if r = 1 then [.value 0] else if r = 0 then [.name 2] else []
  str_earlier := by
    intro r b s h
    split at h
    · cases h
    · split at h
      · cases h; omega
      · cases h
  num_earlier := by
    intro r b n h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; omega
  value_earlier := by
    intro r v h
    split at h
    · simp only [List.mem_singleton, Ref.value.injEq] at h; omega
    · split at h
      · simp only [List.mem_singleton, reduceCtorEq] at h
      · cases h

/-- Who asks by the first one finds the entry and who asks by the other one doesn't: by the file, and also once the first one's hash or its name is kept at the place. (`String.hash` can't be worked out here, but it's the same twice.) -/
example (puts : List Put) :
    let k := Kept.after one 1 puts
    (k.name 0 = none ∨ k.name 0 = some (.num (.str .anonymous "a") 17)) →
    k.order one 1 (.num (.str .anonymous "a") 17) 0 = .eq ∧ k.order one 1 (.num (.str .anonymous "a") 18446744073709551616) 0 = .lt := by
  intro k h
  have kept : k.hashAt one 1 0 = (one.hashes 1)[0]?.getD 0 := Kept.hashAt_is one 1 puts 0
  have same (a : UInt64) : compare a a = .eq := Std.ReflCmp.compare_self
  have by_name (n : Name) (e : (Name.num (.str .anonymous "a") 17).hash = n.hash) : (Name.num (.str .anonymous "a") 17).quickCmp n = (Name.num (.str .anonymous "a") 17).quickCmpAux n := by
    simp only [Name.quickCmp, e, same]
  have by_file (n : Name) (e : (one.hashes 1)[0]?.getD 0 = n.hash) : one.byHashes (one.hashes 1) 1 n 0 = one.cmp 2 n := by
    simp only [Pack.byHashes, e, same]; rfl
  constructor
  · have e : (one.hashes 1)[0]?.getD 0 = (Name.num (.str .anonymous "a") 17).hash := rfl
    rcases h with h | h <;> simp only [Kept.order, kept, e, same, h]
    · rw [by_file _ e]; decide +kernel
    · rw [by_name _ rfl]; decide +kernel
  · have e : (one.hashes 1)[0]?.getD 0 = (Name.num (.str .anonymous "a") 18446744073709551616).hash := rfl
    rcases h with h | h <;> simp only [Kept.order, kept, e, same, h]
    · rw [by_file _ e]; decide +kernel
    · rw [by_name (.num (.str .anonymous "a") 18446744073709551616) rfl]; decide +kernel

/-- So the index, which has every function of a name, may be asked only where no two have one hash. -/
example : place (fun i => match compare (#[(1 : UInt64), 1, 1][i]?.getD 0) 1 with | .eq => .eq | o => o) 3 ≠ some 0 := by decide +kernel

/-- Were something else noted at a place than what the file says, as a hash that was read for another place, the entry that lies there wouldn't be found: so `Put.hash` says what's put there. -/
example : place (fun i => compare (#[(9 : UInt64)][i]?.getD 0) 5) 1 = none ∧ place (fun i => compare (#[(5 : UInt64)][i]?.getD 0) 5) 1 = some 0 := by decide +kernel

/-- A pack with a wrong hash of a name: the entry isn't found. -/
def wrong : Pack Unit where
  nameRow := fun _ => .anonymous
  hash := fun _ => 5
  fields := fun r => if r = 1 then [.value 0] else if r = 0 then [.name 0] else []
  str_earlier := by intro _ _ _ h; cases h
  num_earlier := by intro _ _ _ h; cases h
  value_earlier := by
    intro r v h
    split at h
    · simp only [List.mem_singleton, Ref.value.injEq] at h; omega
    · split at h
      · simp only [List.mem_singleton, reduceCtorEq] at h
      · cases h

example : ¬ wrong.Hashed := fun h => by
  have := h 0
  rw [Pack.name_of_anonymous rfl] at this
  exact absurd this (by decide +kernel)

end Controls

#print axioms place_is_binSearch
#print axioms place_is_contains
#print axioms alone_is_there
#print axioms has_name_is_right
#print axioms hashes_once
#print axioms Kept.hashAt_is
#print axioms asked_again
#print axioms entry_is_there
#print axioms once_is_enough
#print axioms whole_is
#print axioms beside_is
#print axioms by_the_index

end EntriesByName

/-!
# Rows of a pack that are put into a store as they're asked for (`engines/slean-pack/src/asked.rs`, spec 014 FR16)

A pack's names, levels and terms are rows, and a row refers to others by their numbers. `leanchecker` made all of them before its first check, for a
whole package: a minute and all 808,090 constants of Mathlib for a module of two theorems. Now a row goes into the store when somebody asks for
it, with what it refers to (`Asked`), and the ids of the rows that are there are known to all that ask (`InStore`) or for one question (`InOverlay`).

This file proves that who asks gets the same as if all rows had been made: whatever was asked for before, in whichever order, and whatever other
threads put there meanwhile, the id that's given for a row stands for what the row says (`asked_is_right`); and that nobody waits for ever,
however deep a term is (`asking_ends`).

What a row says is the tree that one gets by following its references (`Rows.says`). They go to earlier rows alone: of the same table by the reader's
own check (`TermTables::{name, level, expr, syntax}` refuse a row that refers to a later one, or to itself), and to the tables before it by the
order of the tables, as `number` has them: texts, large numbers, names, levels, lists of levels, syntax, metadata, terms. So all rows of all tables
stand in one order, and a row's number here is its place in that. A row that isn't one ends the question with an error, and nothing is given for it.

What a store gives is an id for each thing that's put there. All that's asked of it here is what slean's store says of itself (`proofs/interner/`): an
id that it gave stands for the same thing from then on, and what it gives for a row's own part with ids in place of the references stands for that.
Which id it is may depend on who came first, and nothing here depends on it.

One round of the loop isn't one step: other threads do theirs between any two of its reads and writes. So each of these is a step here, and what
the others do in between is anything that keeps what they rely on themselves (`Others`); that a thread's own steps are such is `own_is_as_the_others`.
An id that one thread says and another reads brings with it what's behind it (`Ordering::Release` and `Ordering::Acquire`).

| here | in the code | as read |
|---|---|---|
| `Own`, `Round`: a round of the loop | `engines/slean-pack/src/asked.rs` `Asked::id` | `2770cf7f` |
| `Own.lacks`: what a row refers to and the store lacks | `engines/slean-pack/src/asked.rs` `Refers::at` | `ea064666` |
| `Own.given`: a row that has all that it refers to | `engines/slean-pack/src/asked.rs` `Asked::put` | `fa301c7c` |
| `Own.read` | `engines/slean-pack/src/asked.rs` `InStore::get` | `b76d90ba` |
| `Own.say` | `engines/slean-pack/src/asked.rs` `InStore::set` | `ef761c8c` |
| `Own.read` for one question | `engines/slean-pack/src/asked.rs` `InOverlay::get` | `05e4b6c9` |
| `Rows.earlier`: the order of the tables | `engines/slean-pack/src/asked.rs` `number` | `b7ea1896` |
| `Rows.earlier`: a name's | `engines/slean-pack/src/terms.rs` `TermTables::name_as_said` | `63c879f9` |
| the same: a name's, and that a large number's digits are some | `engines/slean-pack/src/terms.rs` `TermTables::name` | `24397eac` |
| the same: a level's | `engines/slean-pack/src/terms.rs` `TermTables::level` | `f99ed4ed` |
| the same: a syntax tree's | `engines/slean-pack/src/terms.rs` `TermTables::syntax` | `cb288c53` |
| the same: a term's | `engines/slean-pack/src/terms.rs` `ExprChecks::expr` | `dc7625f5` |
| `Rows.refs`, `Rows.own`: a row with the store's ids | `engines/slean-pack/src/terms.rs` `TermTables::expr_in` | `eab6cf16` |
| the same: a name's | `engines/slean-pack/src/terms.rs` `TermTables::name_in` | `ad3ac812` |
| the same: a level's | `engines/slean-pack/src/terms.rs` `TermTables::level_in` | `f6ea00c3` |
| the same: a list of levels' | `engines/slean-pack/src/terms.rs` `TermTables::levels_in` | `3bd794dd` |
| the same: a syntax tree's | `engines/slean-pack/src/terms.rs` `TermTables::syntax_in` | `36acab03` |
| the same: a syntax tree's | `engines/slean-pack/src/terms.rs` `IdMaps::syntax` | `ca23450a` |
| the same: where a syntax tree lies | `engines/slean-pack/src/terms.rs` `IdMaps::info` | `0a79634c` |
| the same: a piece of a text | `engines/slean-pack/src/terms.rs` `IdMaps::substring` | `80300946` |
| the same: metadata's | `engines/slean-pack/src/terms.rs` `TermTables::mdata_in` | `90a5202d` |
| the same: metadata's | `engines/slean-pack/src/terms.rs` `IdMaps::kvmap` | `9086e1bf` |
| the same: a large number's | `engines/slean-pack/src/terms.rs` `IdMaps::nat_value` | `959a7d65` |
| `Rows.earlier`, `Rows.own`: a list of levels as it's read | `engines/slean-pack/src/terms.rs` `TermTables::level_list` | `3985cda1` |
| the same: all of it, or the first error | `engines/slean-pack/src/terms.rs` `TermTables::levels` | `0baddb5f` |
| the same: metadata as it's read | `engines/slean-pack/src/terms.rs` `TermTables::mdata` | `02acff17` |
-/

namespace RowsAsked

/-- What a row says: its own part (which node it is, its small numbers, a text), and what it refers to. -/
inductive Tree where
  | node (own : Nat) (parts : List Tree)

/-- A pack's rows, all tables in one order: each one's own part, and the rows that it refers to, which are earlier ones. -/
structure Rows where
  own : Nat → Nat
  refs : Nat → List Nat
  earlier : ∀ r, ∀ x ∈ refs r, x < r

/-- What row `r` says. -/
def Rows.says (p : Rows) (r : Nat) : Tree :=
  .node (p.own r) ((p.refs r).attach.map fun ⟨x, _⟩ => p.says x)
termination_by r
decreasing_by exact p.earlier r x (by assumption)

theorem Rows.says_eq (p : Rows) (r : Nat) : p.says r = .node (p.own r) ((p.refs r).map p.says) := by
  rw [Rows.says]
  simp

/-- Which ids are known for the rows. -/
abbrev Ids := Nat → Option Nat

/-- One thread's question at one moment: what each id of the store stands for, which ids are known for the rows (both are all threads'); the ids that
this thread has read or was given in this round of its loop, each with its row; and the rows that are still to be put there, the next one first. -/
structure State where
  store : Nat → Option Tree
  known : Ids
  seen : List (Nat × Nat)
  todo : List Nat

/-- The store `t` has all that `s` has. -/
def Later (s t : Nat → Option Tree) : Prop := ∀ i x, s i = some x → t i = some x

/-- Each id that's known for a row stands for what the row says. -/
def Knows (p : Rows) (s : Nat → Option Tree) (k : Ids) : Prop := ∀ r i, k r = some i → s i = some (p.says r)

/-- So does each that a thread has seen. -/
def Saw (p : Rows) (s : Nat → Option Tree) (seen : List (Nat × Nat)) : Prop := ∀ x ∈ seen, s x.2 = some (p.says x.1)

def set (k : Ids) (r i : Nat) : Ids := fun x => if x = r then some i else k x

/-- One step of the thread. -/
inductive Own (p : Rows) : State → State → Prop where
  /-- The next row's id is read: it's there already. -/
  | known {s k seen r todo i} (h : k r = some i) : Own p ⟨s, k, seen, r :: todo⟩ ⟨s, k, [], todo⟩
  /-- The id of a row that it refers to is read. -/
  | read {s k seen r todo x i} (h : k x = some i) : Own p ⟨s, k, seen, r :: todo⟩ ⟨s, k, (x, i) :: seen, r :: todo⟩
  /-- Some that it refers to weren't there as they were read: these come first. -/
  | lacks {s k seen r todo} (l : List Nat) (its : ∀ x ∈ l, x ∈ p.refs r) : Own p ⟨s, k, seen, r :: todo⟩ ⟨s, k, [], l ++ r :: todo⟩
  /-- All that it refers to was: the store gives an id for its own part with their ids. -/
  | given {s t k seen r todo i} (its : List (Nat × Nat)) (all : its.map (·.1) = p.refs r) (sub : ∀ x ∈ its, x ∈ seen) (later : Later s t)
      (gives : ∀ ts, its.map (s ·.2) = ts.map some → t i = some (.node (p.own r) ts)) :
      Own p ⟨s, k, seen, r :: todo⟩ ⟨t, k, (r, i) :: seen, r :: todo⟩
  /-- And that's said to all. -/
  | say {s k seen r todo i} (h : (r, i) ∈ seen) : Own p ⟨s, k, seen, r :: todo⟩ ⟨s, set k r i, [], todo⟩

/-- What other threads do meanwhile: they put things into the store, and say ids of rows that are right. -/
inductive Others (p : Rows) : State → State → Prop where
  | more {s t k k' seen todo} (later : Later s t) (more : ∀ r, k r ≠ none → k' r ≠ none) (right : Knows p s k → Knows p t k') :
      Others p ⟨s, k, seen, todo⟩ ⟨t, k', seen, todo⟩

inductive Runs (p : Rows) : State → State → Prop where
  | start {a} : Runs p a a
  | own {a b c} (h : Runs p a b) (h' : Own p b c) : Runs p a c
  | others {a b c} (h : Runs p a b) (h' : Others p b c) : Runs p a c

theorem ids_say {p : Rows} {s : Nat → Option Tree} {seen : List (Nat × Nat)} (h : Saw p s seen) :
    ∀ {its : List (Nat × Nat)}, (∀ x ∈ its, x ∈ seen) → its.map (s ·.2) = ((its.map (·.1)).map p.says).map some
  | [], _ => rfl
  | x :: its, sub => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h x (sub x (List.mem_cons_self ..)), ids_say h fun y hy => sub y (List.mem_cons_of_mem _ hy)⟩

/-- All that's known and seen is right. -/
def Right (p : Rows) (a : State) : Prop := Knows p a.store a.known ∧ Saw p a.store a.seen

theorem Own.right {p : Rows} {a b : State} (h : Right p a) (st : Own p a b) : Right p b := by
  obtain ⟨hk, hs⟩ := h
  cases st with
  | known _ => exact ⟨hk, fun _ hx => absurd hx List.not_mem_nil⟩
  | read e =>
    refine ⟨hk, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hk _ _ e
    · exact hs x hx
  | lacks _ _ => exact ⟨hk, fun _ hx => absurd hx List.not_mem_nil⟩
  | given its all sub later gives =>
    refine ⟨fun r i e => later _ _ (hk r i e), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [Rows.says_eq, ← all]
      exact gives _ (ids_say hs sub)
    · exact later _ _ (hs x hx)
  | say h =>
    refine ⟨fun x j e => ?_, fun _ hx => absurd hx List.not_mem_nil⟩
    simp only [set] at e
    split at e
    · rename_i hx
      cases e
      rw [hx]
      exact hs _ h
    · exact hk x j e

/-- What a thread does is what the others count on: to each of them it's one of the steps that others do. -/
theorem own_is_as_the_others {p : Rows} {a b : State} (h : Right p a) (st : Own p a b) (seen : List (Nat × Nat)) (todo : List Nat) :
    Others p ⟨a.store, a.known, seen, todo⟩ ⟨b.store, b.known, seen, todo⟩ := by
  have right := (st.right h).1
  cases st with
  | known _ | read _ | lacks _ _ => exact .more (fun _ _ e => e) (fun _ e => e) fun _ => right
  | given _ _ _ later _ => exact .more later (fun _ e => e) fun _ => right
  | say _ =>
    refine .more (fun _ _ e => e) (fun x e => ?_) fun _ => right
    simp only [set]
    split <;> simp_all

theorem Runs.right {p : Rows} {a b : State} (h : Right p a) (st : Runs p a b) : Right p b := by
  induction st with
  | start => exact h
  | own _ h' ih => exact h'.right ih
  | others _ h' ih =>
    cases h' with
    | more later _ right => exact ⟨right ih.1, fun x hx => later _ _ (ih.2 x hx)⟩

/-- The row that was asked for is known, or still to be put there. -/
theorem Runs.asked {p : Rows} {a b : State} {r : Nat} (h : r ∈ a.todo ∨ a.known r ≠ none) (st : Runs p a b) : r ∈ b.todo ∨ b.known r ≠ none := by
  induction st with
  | start => exact h
  | own _ h' ih =>
    cases h' with
    | known h =>
      rcases ih with ih | ih
      · rcases List.mem_cons.1 ih with rfl | ih
        · exact .inr (by simp [h])
        · exact .inl ih
      · exact .inr ih
    | read _ => exact ih
    | lacks _ _ => exact ih.imp_left (List.mem_append.2 <| .inr ·)
    | given _ _ _ _ _ => exact ih
    | say _ =>
      rcases ih with ih | ih
      · rcases List.mem_cons.1 ih with rfl | ih
        · exact .inr (by simp [set])
        · exact .inl ih
      · refine .inr ?_
        simp only [set]
        split <;> simp_all
  | others _ h' ih =>
    cases h' with
    | more _ more _ => exact ih.imp_right (more _)

/-- **The answer is what the row says**: once nothing is left to be put there, the row that was asked for has an id, which stands for what the row
says; whatever was known before, and whatever other threads put there meanwhile. -/
theorem asked_is_right {p : Rows} {a b : State} {r : Nat} (h : Knows p a.store a.known) (asked : a.todo = [r]) (new : a.seen = []) (st : Runs p a b)
    (done : b.todo = []) : ∃ i, b.known r = some i ∧ b.store i = some (p.says r) := by
  have := st.asked (r := r) (.inl (by simp [asked]))
  obtain ⟨i, e⟩ := Option.ne_none_iff_exists'.1 (this.resolve_left (by simp [done]))
  exact ⟨i, e, (st.right ⟨h, fun x hx => absurd (new ▸ hx) List.not_mem_nil⟩).1 r i e⟩

/-! ## It ends -/

/-- One round of the loop, by what's known and what's still to be put there, as it begins and as it ends. `n`: how many rows there are, of all tables,
so that whatever another thread says an id for is below it. -/
inductive Round (p : Rows) (n : Nat) : Ids × List Nat → Ids × List Nat → Prop where
  /-- The next row is there already. -/
  | known {k r todo} (h : k r ≠ none) : Round p n (k, r :: todo) (k, todo)
  /-- It isn't, and something that it refers to isn't either. -/
  | lacks {k r todo} (l : List Nat) (h : k r = none) (some_ : l ≠ []) (its : ∀ x ∈ l, x ∈ p.refs r ∧ k x = none) :
      Round p n (k, r :: todo) (k, l ++ r :: todo)
  /-- It's put there. -/
  | put {k r todo i} (h : k r = none) : Round p n (k, r :: todo) (set k r i, todo)
  /-- Any of these, and another thread said an id for a row that had none, whichever it was and whenever in the round. -/
  | beside {k k' todo todo'} (more : ∀ r, k r ≠ none → k' r ≠ none) {r} (lt : r < n) (hr : k r = none) (hr' : k' r ≠ none) :
      Round p n (k, todo) (k', todo')

/-- How many rows below `n` have no id. -/
def unknown (k : Ids) : Nat → Nat
  | 0 => 0
  | n + 1 => unknown k n + if k n = none then 1 else 0

/-- How far it is as long as no row gets an id: those that have one are taken away from the top, and else what comes first is an earlier row each
time. -/
def rest (n : Nat) (k : Ids) : List Nat → Nat
  | [] => 0
  | r :: todo => if k r = none then r + 1 else n + 1 + todo.length

theorem unknown_le {k k' : Ids} (h : ∀ r, k r ≠ none → k' r ≠ none) : ∀ n, unknown k' n ≤ unknown k n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := unknown_le h n
    have := h n
    simp only [unknown]
    split <;> split <;> simp_all <;> omega

theorem unknown_lt {k k' : Ids} (h : ∀ r, k r ≠ none → k' r ≠ none) {r : Nat} (hr : k r = none) (hr' : k' r ≠ none) :
    ∀ {n}, r < n → unknown k' n < unknown k n
  | n + 1, lt => by
    have le := unknown_le h n
    have := h n
    simp only [unknown]
    rcases Nat.lt_or_ge r n with l | g
    · have := unknown_lt h hr hr' l
      split <;> split <;> simp_all <;> omega
    · obtain rfl : r = n := by omega
      simp only [hr, hr', ite_true, ite_false]
      omega

/-- How far a question is that's about rows below `n`. -/
def left (n : Nat) (a : Ids × List Nat) : Nat × Nat := (unknown a.1 n, rest n a.1 a.2)

theorem Round.nearer {p : Rows} {n : Nat} {a b : Ids × List Nat} (below : ∀ r ∈ a.2, r < n) (st : Round p n a b) :
    Prod.Lex (· < ·) (· < ·) (left n b) (left n a) := by
  cases st with
  | @known k r todo e =>
    refine Prod.Lex.right _ ?_
    show rest n k todo < rest n k (r :: todo)
    cases todo with
    | nil => simp [rest, e]
    | cons x xs =>
      have hx : x < n := below x (by simp)
      simp only [rest, e, List.length_cons]
      split <;> simp <;> omega
  | @lacks k r todo l e some_ its =>
    refine Prod.Lex.right _ ?_
    show rest n k (l ++ r :: todo) < rest n k (r :: todo)
    cases l with
    | nil => exact absurd rfl some_
    | cons x xs =>
      have hx := its x (by simp)
      have := p.earlier _ _ hx.1
      simp [rest, e, hx.2]
      omega
  | @put k r todo i e =>
    refine Prod.Lex.left _ _ ?_
    exact unknown_lt (fun x hx => by simp only [set]; split <;> simp_all) e (by simp [set]) (below r (by simp))
  | beside more lt hr hr' => exact Prod.Lex.left _ _ (unknown_lt more hr hr' lt)

/-- **Every question ends**: no thread goes through its loop for ever, whatever others do meanwhile. -/
theorem asking_ends (p : Rows) (n : Nat) : WellFounded fun b a : Ids × List Nat => (∀ r ∈ a.2, r < n) ∧ Round p n a b := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) (left n)) ?_ (InvImage.wf _ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf)
  rintro b a ⟨below, st⟩
  exact st.nearer below

/-- And what's to be put there stays below `n`: a row refers to earlier ones. -/
theorem lacks_below {p : Rows} {n r : Nat} {l todo : List Nat} (below : ∀ x ∈ r :: todo, x < n) (its : ∀ x ∈ l, x ∈ p.refs r) :
    ∀ x ∈ l ++ r :: todo, x < n := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Nat.lt_trans (p.earlier _ _ (its x hx)) (below _ (List.mem_cons_self ..))
  · exact below x hx

end RowsAsked

#print axioms RowsAsked.asked_is_right
#print axioms RowsAsked.own_is_as_the_others
#print axioms RowsAsked.asking_ends
#print axioms RowsAsked.lacks_below

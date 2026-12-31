/-!
# The queue whose turn it is stands first (`engines/slean-rt-core/src/task_workers.rs`, spec 010 FR83, FR106)

Each session has a queue, and a queue with claims (tasks that have begun, and that no thread has yet) has a row at the workers. Whose claim the next thread gets goes by the row's turn: first those of sessions that have ended, then whose tasks compute the
fewest, then whose last turn is the longest ago (`At`). slean keeps the turns of all rows with claims in a set, whose first one is the next, and a row changes at one place alone (`All::changes`), which puts its turn where it belongs. This file proves, for
any number of rows and any changes:

* the set has the turn of each row with claims and nothing else (`kept`). So the first of it is the row that a look through all of them would find (`first_is_the_next`), and none with claims is ever forgotten (`none_is_none`);
* a claim that has lain in a worker's pocket for a while (spec 010 FR96) stands among its session's where it would stand if it had been put there at once (`as_if_it_had_been_there`): so they come in the order in which they began;
* a session none of whose tasks computes comes before each one that has had a turn since its own last one, however many tasks that one queues (`who_had_a_turn_comes_after`). So what one module queues doesn't keep another one's next task.

A turn has its queue's number in it, which no other queue has. That's why two rows never have the same turn, and one that's taken out of the set is that row's (`own`). Whether the first one may run at all is asked after that, by the seats (`All::has_seat`).

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `change`, `at_` | `engines/slean-rt-core/src/task_workers.rs` `All::changes` | `7521516c` |
| `change`: how many compute | `engines/slean-rt-core/src/task_workers.rs` `All::count` | `c325f3c5` |
| `change`: how one sits from now on | `engines/slean-rt-core/src/task_workers.rs` `All::sits` | `36a08f5b` |
| `change`, `takes`: a claim is a worker's, and that's its row's turn | `engines/slean-rt-core/src/task_workers.rs` `All::takes` | `ccebf725` |
| `change`: a task has ended | `engines/slean-rt-core/src/task_workers.rs` `All::ends` | `ba58ecbb` |
| `change`: claims come in | `engines/slean-rt-core/src/task_workers.rs` `All::claims` | `1b3c4aa7` |
| `inPlace` | `engines/slean-rt-core/src/task_workers.rs` `Row::puts` | `b93c4243` |
| `t` of `inPlace`, for a worker's next one: when it was put into the pocket, or its task ended | `engines/slean-rt-core/src/task_workers.rs` `Pool::goes_on_with` | `cc09d0d2` |
| `change`, `inPlace`: one comes in that was in a pocket | `engines/slean-rt-core/src/task_workers.rs` `All::claims_one` | `c016fb93` |
| `t` of `inPlace`: when it was put into the pocket | `engines/slean-rt-core/src/task_workers.rs` `Pocket::puts` | `116a062f` |
| `first_is_the_next`: the first of the set | `engines/slean-rt-core/src/task_workers.rs` `All::next` | `6c74ba77` |
| `change`: a session has ended | `engines/slean-rt-core/src/task_workers.rs` `Pool::lets_go_of` | `b9ba62c9` |
-/

namespace TaskOrder

variable {σ Turn : Type}

/-- What's in the rows, by their queues' numbers, and the set of turns. (A queue without a row is one whose row has no claims.) -/
structure State (σ Turn : Type) where
  of : Nat → σ
  order : Turn → Prop

/-- `All::changes`: the row `q` becomes `x`. Its old turn is taken out if it had one, and its new one put in if it has one. -/
def change [DecidableEq Turn] (turnOf : Nat → σ → Option Turn) (st : State σ Turn) (q : Nat) (x : σ) : State σ Turn where
  of i := if i = q then x else st.of i
  order t := (st.order t ∧ turnOf q (st.of q) ≠ some t) ∨ turnOf q x = some t

/-- The set has the turns of all rows that have one, and nothing else. -/
def Kept (turnOf : Nat → σ → Option Turn) (st : State σ Turn) : Prop := ∀ t, st.order t ↔ ∃ q, turnOf q (st.of q) = some t

/-- A turn says whose it is. -/
def Own (turnOf : Nat → σ → Option Turn) : Prop := ∀ q q' x x' t, turnOf q x = some t → turnOf q' x' = some t → q = q'

/-- **Theorem.** That stays so, whatever becomes of a row. -/
theorem kept [DecidableEq Turn] {turnOf : Nat → σ → Option Turn} (own : Own turnOf) {st : State σ Turn} (h : Kept turnOf st) (q : Nat) (x : σ) :
    Kept turnOf (change turnOf st q x) := by
  intro t
  simp only [change]
  constructor
  · rintro (⟨o, n⟩ | n)
    · obtain ⟨p, hp⟩ := (h t).1 o
      have pq : p ≠ q := fun e => n (e ▸ hp)
      exact ⟨p, by simpa [pq] using hp⟩
    · exact ⟨q, by simpa using n⟩
  · rintro ⟨p, hp⟩
    by_cases pq : p = q
    · subst pq; exact .inr (by simpa using hp)
    · have hp : turnOf p (st.of p) = some t := by simpa [pq] using hp
      exact .inl ⟨(h t).2 ⟨p, hp⟩, fun e => pq (own _ _ _ _ _ hp e)⟩

/-- In the beginning there are no rows, and the set is empty. -/
theorem of_none (turnOf : Nat → σ → Option Turn) (d : σ) (h : ∀ q, turnOf q d = none) : Kept turnOf ⟨fun _ => d, fun _ => False⟩ := by
  intro t; simp [h]

/-- A row of `All::rows`, as far as its turn goes: whether its session has ended, how many claims it has, how many of its tasks compute, and when it last had its turn. -/
structure Row where
  isLeft : Bool
  claims : Nat
  compute : Nat
  round : Nat

abbrev At := Bool × Nat × Nat × Nat

/-- `At`: a row without claims has none. -/
def at_ (q : Nat) (r : Row) : Option At := if r.claims = 0 then none else some (!r.isLeft, r.compute, r.round, q)

theorem own : Own at_ := by
  intro q q' x x' t h h'
  simp only [at_] at h h'
  split at h
  · cases h
  split at h'
  · cases h'
  have h := Option.some.inj h; have h' := Option.some.inj h'
  exact congrArg (·.2.2.2) (h.trans h'.symm)

/-- **Theorem.** The first of the set is a row that has claims, and none that has claims comes before it: the one that a look through all rows would find. (`le` is the order of `At`.) -/
theorem first_is_the_next {st : State Row At} (h : Kept at_ st) (le : At → At → Prop) {t : At} (first : st.order t) (least : ∀ t', st.order t' → le t t') :
    ∃ q, at_ q (st.of q) = some t ∧ t.2.2.2 = q ∧ 0 < (st.of q).claims ∧ ∀ q' t', at_ q' (st.of q') = some t' → le t t' := by
  obtain ⟨q, hq⟩ := (h t).1 first
  refine ⟨q, hq, ?_, ?_, fun q' t' h' => least t' ((h t').2 ⟨q', h'⟩)⟩
  · simp only [at_] at hq; split at hq <;> simp_all; rw [← hq]
  · simp only [at_] at hq; split at hq
    · cases hq
    · omega

/-- **Theorem.** If the set is empty, no row has a claim. -/
theorem none_is_none {st : State Row At} (h : Kept at_ st) (e : ∀ t, ¬ st.order t) (q : Nat) : (st.of q).claims = 0 := by
  by_cases c : (st.of q).claims = 0
  · exact c
  · exact absurd ((h _).2 ⟨q, by simp only [at_, ite_eq_right c]; rfl⟩) (e _)

/-- **Control.** If a row changed without that, its old turn would stay: one that has no claims any more could still come first. -/
theorem bug_a_row_changes_beside_it :
    ∃ (st : State Row At) (x : Row), Kept at_ st ∧ ¬ Kept at_ { st with of := fun i => if i = 0 then x else st.of i } := by
  refine ⟨change at_ ⟨fun _ => ⟨false, 0, 0, 0⟩, fun _ => False⟩ 0 ⟨false, 1, 0, 0⟩, ⟨false, 0, 0, 0⟩, kept own (of_none _ _ fun _ => rfl) _ _, fun h => ?_⟩
  obtain ⟨q, hq⟩ := (h (true, 0, 0, 0)).1 (.inr rfl)
  by_cases z : q = 0 <;> simp [at_, z, change] at hq

/-! ## A claim that lay in a pocket (spec 010 FR96)

The claims of a row (`Row::claims` in the code) are in the order in which they were put there, each with the time of that: it never goes back. -/

/-- `Row::puts`: the claim `c`, which was put into a pocket at the time `t`, goes behind all that were put into the row by then. -/
def inPlace {α : Type} (t : Nat) (c : α) (all : List (Nat × α)) : List (Nat × α) :=
  all.takeWhile (fun x => decide (x.1 ≤ t)) ++ (t, c) :: all.dropWhile (fun x => decide (x.1 ≤ t))

/-- **Theorem.** It stands where it would stand if it had been put there at once: behind all that were there by then, and before all that came later. -/
theorem as_if_it_had_been_there {α : Type} (t : Nat) (c : α) (before later : List (Nat × α)) (b : ∀ x ∈ before, x.1 ≤ t) (l : ∀ x ∈ later, t < x.1) :
    inPlace t c (before ++ later) = before ++ (t, c) :: later := by
  have none_of (p : List (Nat × α)) (h : ∀ x ∈ p, t < x.1) :
      p.takeWhile (fun x => decide (x.1 ≤ t)) = [] ∧ p.dropWhile (fun x => decide (x.1 ≤ t)) = p := by
    cases p with
    | nil => exact ⟨rfl, rfl⟩
    | cons x p =>
      have : ¬ x.1 ≤ t := Nat.not_le_of_gt (h x (by simp))
      simp [List.takeWhile, List.dropWhile, this]
  induction before with
  | nil => have ⟨a, b⟩ := none_of later l; simp [inPlace, a, b]
  | cons x before ih =>
    have here : x.1 ≤ t := b x (by simp)
    have ih := ih (fun y h => b y (by simp [h]))
    simp only [inPlace] at ih ⊢
    simp [here, ih]

/-- **Control.** Behind all that are there by now it would come after those that began later. -/
theorem bug_it_goes_behind_all : ∃ (before later : List (Nat × Nat)), (∀ x ∈ before, x.1 ≤ 1) ∧ (∀ x ∈ later, 1 < x.1) ∧
    before ++ later ++ [(1, 7)] ≠ before ++ (1, 7) :: later :=
  ⟨[], [(2, 8)], by simp, by simp, by simp⟩

/-! ## Each session gets its turn (spec 010 FR83) -/

/-- The order of `At`, for two rows whose sessions haven't ended. -/
def Before (x y : Nat × Row) : Prop :=
  x.2.compute < y.2.compute ∨ x.2.compute = y.2.compute ∧ (x.2.round < y.2.round ∨ x.2.round = y.2.round ∧ x.1 < y.1)

/-- `All::takes`: the first claim of the row `q` is a worker's, and that's its last turn. `now` is more than any row's round (`All::round`). -/
def takes (now : Nat) (of : Nat → Row) (q : Nat) : Nat → Row :=
  fun i => if i = q then { of i with claims := (of i).claims - 1, compute := (of i).compute + 1, round := now } else of i

/-- **Theorem.** A session that waits with none of its tasks at work comes before each one that has had its turn since: whatever that one's tasks do then, and however many it queues. So the others have a turn
each before it at most, and not one of them two. -/
theorem who_had_a_turn_comes_after {of : Nat → Row} {now p q : Nat} (pq : p ≠ q) (idle : (of p).compute = 0) (older : (of p).round < now) (compute : Nat) :
    Before (p, takes now of q p) (q, { takes now of q q with compute }) := by
  simp only [takes, Before, ite_eq_right pq, ite_true, idle]
  omega

end TaskOrder

#print axioms TaskOrder.kept
#print axioms TaskOrder.of_none
#print axioms TaskOrder.own
#print axioms TaskOrder.first_is_the_next
#print axioms TaskOrder.none_is_none
#print axioms TaskOrder.bug_a_row_changes_beside_it
#print axioms TaskOrder.as_if_it_had_been_there
#print axioms TaskOrder.bug_it_goes_behind_all
#print axioms TaskOrder.who_had_a_turn_comes_after

/-!
# No task that has begun is left lying (`engines/slean-rt-core/src/task_workers.rs`, spec 010 FR77, FR83, FR91, FR96)

Which of a session's tasks begin, and when, is its queue's matter (spec 010 FR110, FR114). What has begun there and has no thread yet is a claim, and all claims lie with the task manager's workers. How many of these tasks compute at once goes by
seats. So a claim may have to wait: for a seat, for the clock (FR77, FR83), or since the system gives no thread (FR91). What could go wrong is that one may run and nobody comes: all that could sleep, or are at something that never ends. This file
has the rules as the code has them, for any number of threads and claims and any order of their steps, and proves that this doesn't happen:

* As long as something is owed, a thread is on its way to the workers' lock, or none may run, or only the clock allows one and one that sleeps looks by it, or the system gives no thread, nobody sleeps, and a task computes, whose worker takes the
  claim as it ends (`somebody_sees_to_it`). Once nobody is on its way any more, that's how it is (`nothing_is_left`).
* One claim at a time may lie in the pocket of the worker whose task has let it begin, which needs no lock. As long as it does, that worker has yet to ask who comes, or somebody is on his way, or somebody who was has yet to look there. So once
  all of these are through, the pocket is empty. And whoever is on his way gets somewhere, whatever that worker's task does (`each_round_gets_on`), also one that
  looks on beside others that fill their pockets again and again (`who_looks_on_comes`).
* A worker whose task ends goes on without a look at the lock where it has claimed the next task of its queue. It does so only where there's a seat for each claim and for each module that one is kept for, and a thread that comes: so it takes nobody's
  (`who_goes_on_takes_nobodys_seat`), and where a claim waits for a seat or a thread, it asks (`who_ends_a_task_asks`).
* Where no seat is free, a claim of a program by itself gets one all the same, unless enough workers come anyway (`says_no_only_where_enough_come`): each of its tasks that has begun has a worker in Lean's runtime, so another one may wait for it.

Whose claim comes next is in `TaskOrder.lean`.

**How it's read.** Each hold of the workers' lock is one step, and ends with `looks`, or whoever had it looks later, in a hold of its own (`State.others`). What isn't said of a state, any step may choose: what `All::next` says after it (`may`: that goes
by seats, turns, the clock and what the queues say), how many tasks compute, and whether the system gives a thread. So the theorems hold whatever the times in the code are.

A worker fills its pocket without the lock, and asks after that who comes (`Pool::wakes`). Whoever was on his way says at the end of his hold that he isn't any more, and looks into the pockets after that (`Pool::looks_after`). Each of these is a step of its own
here, and they can be taken one after the other: both have a `SeqCst` fence between what they write and what they read of the other one, so of two that do it at the same moment one sees what the other has written.

That these steps are the code's is by reading. `proofs/tasks-as-leans/Search/Pool.lean` has the code itself, access by access, for small programs and every order of their steps (`lake build pool` there): whoever changes a function of this table's changes it there as well, and
runs it.

**Taken as given:** a thread that was woken, or that the system has given, gets a processor some time; whoever puts claims there asks afterwards who's to be woken (`Pool::wakes`, in `TaskManager::after_that`, `lending` and `serves`); a
task that begins to wait has one that computes less, and `looks` is asked in that hold; and where the system gives no thread and nobody computes, the process ends (`crate::stop::no_thread`, FR91).

**Not here:** the process's end (`EndWithoutFreeing.lean`), tasks with a thread of their own, and those that a session leaves.

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `looks` | `engines/slean-rt-core/src/task_workers.rs` `Pool::looks_in` | `56e822c2` |
| `looks`: at the end of a hold | `engines/slean-rt-core/src/task_workers.rs` `Pool::looks` | `31bf6f94` |
| `Step.gives`, `refuses`, `refusedWaits`, `refusedLooks`, `refusedMine`; whom `looks` has chosen is woken or started | `engines/slean-rt-core/src/task_workers.rs` `Pool::does` | `66f426db` |
| `Does`, `Step.comes`, `other`: `takes`, `sleeps`, `told`; `looksOn`; `getsUp`: its time is over; `findsSomeAsleep` | `engines/slean-rt-core/src/task_workers.rs` `Pool::gets` | `00fbf233` |
| `findsOne`, `findsNothing`, `findsSome` | `engines/slean-rt-core/src/task_workers.rs` `Pool::looks_after` | `76b9cbe8` |
| `Round.next`: a round | `engines/slean-rt-core/src/task_workers.rs` `Pool::gets` | `00fbf233` |
| `Round.free`; `isFree` | `engines/slean-rt-core/src/task_workers.rs` `Pool::has_one_free` | `cb0a517a` |
| `seesTo` | `engines/slean-rt-core/src/task_workers.rs` `Pool::sees_to_pockets` | `cee26708` |
| `seesTo`: `is_any` says that something lies in a pocket | `engines/slean-rt-core/src/task_workers.rs` `Pool::looks_for` | `b4a59a02` |
| `empties` | `engines/slean-rt-core/src/task_workers.rs` `Pool::empties` | `22f96cb2` |
| `empties`, of one worker's | `engines/slean-rt-core/src/task_workers.rs` `Pool::empties_one` | `110c11d5` |
| `isTaken`; `Looks.comesAfter`: what he does at one look | `engines/slean-rt-core/src/task_workers.rs` `Pool::looks_once` | `e6f16221` |
| `goesOn`, and `puts`: its next one, where it had something in its pocket | `engines/slean-rt-core/src/task_workers.rs` `Pool::goes_on_with` | `cc09d0d2` |
| `puts` | `engines/slean-rt-core/src/task_workers.rs` `Pocket::puts` | `116a062f` |
| `goesOn`, `isTaken`, `empties` | `engines/slean-rt-core/src/task_workers.rs` `Pocket::takes` | `0966d406` |
| `Step.turns`: a task has ended, and its worker gets its next one by the lock | `engines/slean-rt-core/src/task_workers.rs` `Pool::asks` | `b913fb7a` |
| the same, for all who have asked by then | `engines/slean-rt-core/src/task_workers.rs` `Pool::answers` | `f9338d0e` |
| `Does.leaves` | `engines/slean-rt-core/src/task_workers.rs` `Pool::leaves_for_good` | `a4727bb4` |
| `Step.changes`: claims come in; `puts` | `engines/slean-rt-core/src/task_workers.rs` `Pool::owes` | `fe460270` |
| `Step.asks`, `relies`, `seesToIt` | `engines/slean-rt-core/src/task_workers.rs` `Pool::wakes` | `238ac595` |
| `Step.turns`: a task begins to wait | `engines/slean-rt-core/src/task_workers.rs` `Pool::waits` | `28773e4d` |
| `Step.turns`: it goes on | `engines/slean-rt-core/src/task_workers.rs` `Pool::goes_on` | `926a954f` |
| `Step.turns`: a seat is given up for another wait, or not | `engines/slean-rt-core/src/task_workers.rs` `Pool::lends` | `e43796a3` |
| `Step.turns`: a session's claims are the caller's, and its tasks have no seats | `engines/slean-rt-core/src/task_workers.rs` `Pool::lets_go_of` | `b9ba62c9` |
| `Step.getsUp`: it's told something | `engines/slean-rt-core/src/task_workers.rs` `Pool::tells` | `73246129` |
| `watches`: whoever gets up isn't the one that looks by the clock any more | `engines/slean-rt-core/src/task_workers.rs` `All::gets_up` | `56e315e1` |
| `owed`, `busy`: a claim is a worker's | `engines/slean-rt-core/src/task_workers.rs` `All::takes` | `ccebf725` |
| `owed`, `busy`: a task has ended | `engines/slean-rt-core/src/task_workers.rs` `All::ends` | `ba58ecbb` |
| `may` | `engines/slean-rt-core/src/task_workers.rs` `All::next` | `6c74ba77` |
| `Numbers.isTight`; `Looks.many`: how many pockets there are, said in each hold in which one is given out | `engines/slean-rt-core/src/task_workers.rs` `Pool::says` | `36a5e23c` |
| `Numbers.noSeat`; `may`; `Its.saysNo` | `engines/slean-rt-core/src/task_workers.rs` `All::has_seat` | `5e343c94` |
| `Its.sit` | `engines/slean-rt-core/src/task_workers.rs` `All::count` | `c325f3c5` |
| `Its.running` | `engines/slean-rt-core/src/task_queue.rs` `Queue::running` | `cbdaf6db` |
| who goes on without asking | `engines/slean-rt-core/src/task_workers.rs` `Pool::may_go_on` | `43d17be7` |
-/

namespace TaskWakeups

/-- What `All::next` says of what's owed. -/
inductive May where
  /-- One more may run: a thread that asks gets a claim. -/
  | now
  /-- Only the clock allows one, unless something changes. -/
  | later
  /-- None may, whatever the clock says. -/
  | never
deriving DecidableEq

/-- What lies in a worker's pocket (`Pocket`). -/
inductive Lies where
  | nothing
  /-- A claim that its worker has put there, who hasn't asked yet who comes (`OWES`). -/
  | new
  /-- One for which he has asked since: somebody came. -/
  | relied
deriving DecidableEq

/-- What the workers' lock guards (`All`), what its threads are at, and one pocket, by its number, whoever has that. (What lies in the others may come among the claims at any time: so what's proved of this one holds of each.) -/
structure State where
  /-- The claims that no thread has yet (`All::owed`). -/
  owed : Nat := 0
  may : May := .never
  /-- Threads that were woken or started for what's owed, or that look on: they're on their way to the lock (`All::coming`, and `Pool::coming` for who doesn't have the lock). -/
  coming : Nat := 0
  /-- Others on their way there, which look at the end of their hold, too: one whose task has ended, or that was told something, or whose time to sleep is over; and whoever has
  put claims there or has given a seat up, and has yet to ask who's to be woken (`Pool::wakes`). -/
  others : Nat := 0
  sleepers : Nat := 0
  /-- One of those looks by the clock (`All::watcher`). -/
  watches : Bool := false
  /-- Workers whose tasks compute. -/
  busy : Nat := 0
  /-- Workers whose tasks wait. -/
  waits : Nat := 0
  /-- The system has refused the last thread, though a task computes: a worker whose task ends takes what's owed then (FR91). -/
  refused : Bool := false
  pocket : Lies := .nothing
  /-- Threads that were on their way and have said that they aren't any more, and have yet to look into that pocket. (For one that the system has refused whoever asked for it does both.) -/
  lookers : Nat := 0

/-- `looks_in`: the end of a hold. (A thread that's started counts as one that comes, until the system refuses it.) -/
def looks (s : State) : State :=
  if s.owed = 0 ∨ 0 < s.coming then s else
  match s.may with
  | .never => s
  | .later =>
    if s.watches then s
    else if 0 < s.sleepers then { s with watches := true }
    else { s with coming := 1 }
  | .now =>
    if 0 < s.sleepers then { s with sleepers := s.sleepers - 1, watches := s.watches && decide (1 < s.sleepers), coming := 1 }
    else { s with coming := 1 }

/-- All that lies in pockets is owed from now on: `n` in those of others, and what this one has. -/
def empties (s : State) (n : Nat) : State :=
  { s with owed := s.owed + n + (if s.pocket = .nothing then 0 else 1), pocket := .nothing }

/-- `sees_to_pockets`: something lies in a pocket. If somebody comes, that's his. Else one is woken or started for it where a seat is free, and where none is it's owed from now on, so that whoever ends
a task asks for it. -/
def seesTo (s : State) (isFree : Bool) (n : Nat) (m : May) : State :=
  if 0 < s.coming then s
  else if isFree then { s with sleepers := s.sleepers - 1, watches := s.watches && decide (1 < s.sleepers), coming := 1 }
  else looks { empties s n with may := m }

/-- Somebody sees to what's owed. -/
def Seen (s : State) : Prop :=
  s.owed = 0 ∨ 0 < s.coming ∨ 0 < s.others ∨ s.may = .never ∨ s.may = .later ∧ s.watches = true ∨ s.refused = true ∧ 0 < s.busy ∧ s.sleepers = 0

/-- Somebody sees to what lies in the pocket: its worker has yet to ask, or one is on its way, or one that was has yet to look. -/
def PocketSeen (s : State) : Prop := s.pocket ≠ .relied ∨ 0 < s.coming ∨ 0 < s.lookers

theorem looks_sees (s : State) : Seen (looks s) := by
  unfold looks
  split
  · rename_i h; exact h.elim .inl fun h => .inr (.inl h)
  split
  · rename_i h; exact .inr (.inr (.inr (.inl h)))
  · rename_i h
    split
    · rename_i w; exact .inr (.inr (.inr (.inr (.inl ⟨h, w⟩))))
    split
    · exact .inr (.inr (.inr (.inr (.inl ⟨h, rfl⟩))))
    · exact .inr (.inl Nat.one_pos)
  · split <;> exact .inr (.inl Nat.one_pos)

theorem looks_pocket (s : State) : (looks s).pocket = s.pocket ∧ (looks s).lookers = s.lookers ∧ s.coming ≤ (looks s).coming := by
  unfold looks
  split
  · exact ⟨rfl, rfl, Nat.le_refl _⟩
  · rename_i h
    have c : s.coming = 0 := by omega
    split
    · exact ⟨rfl, rfl, Nat.le_refl _⟩
    · split
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · split <;> simp [c]
    · split <;> simp [c]

/-- Whatever a hold does, its end takes nobody's look into the pocket away. -/
theorem PocketSeen.looks {s : State} (h : PocketSeen s) : PocketSeen (looks s) := by
  have ⟨p, l, c⟩ := looks_pocket s
  unfold PocketSeen at *
  rw [p, l]
  exact h.imp id (Or.imp (Nat.lt_of_lt_of_le · c) id)

theorem seesTo_sees {s : State} (isFree : Bool) (n : Nat) (m : May) : Seen (seesTo s isFree n m) ∧ PocketSeen (seesTo s isFree n m) := by
  unfold seesTo
  split
  · rename_i h; exact ⟨.inr (.inl h), .inr (.inl h)⟩
  split
  · exact ⟨.inr (.inl Nat.one_pos), .inr (.inl Nat.one_pos)⟩
  · exact ⟨looks_sees _, PocketSeen.looks (.inl (by simp [empties]))⟩

/-- What a thread does in its hold of the lock once it has come there (`gets`), before it looks. -/
inductive Does : State → State → Prop where
  /-- It takes a claim, by which another one may run or none. -/
  | takes {s} (m : May) (o : 0 < s.owed) (n : s.may = .now) : Does s { s with owed := s.owed - 1, busy := s.busy + 1, may := m }
  /-- It finds none that may run, and sleeps. -/
  | sleeps {s} (n : s.owed = 0 ∨ s.may ≠ .now) : Does s { s with sleepers := s.sleepers + 1 }
  /-- It was told something, which it does without the lock, and comes back. -/
  | told {s} : Does s { s with others := s.others + 1 }
  /-- It leaves for good. -/
  | leaves {s} : Does s s

/-- What the threads do, the tasks, the clock and the system, in any order. -/
inductive Step : State → State → Prop where
  /-- One that was woken or started has the lock. (Whatever has changed by its own doing changes what `next` says.) At the end of its hold it says that it's on its way no more, and has yet to look into the pocket. (One
  that looks on is on its way all the while.) -/
  | comes {s s'} (c : 0 < s.coming) (d : Does { s with coming := s.coming - 1 } s') : Step s (looks { s' with lookers := s'.lookers + 1 })
  | other {s s'} (c : 0 < s.others) (m : May) (d : Does { s with others := s.others - 1, may := m } s') : Step s (looks s')
  /-- Another one looks on, before it sleeps, and is on its way by that: for a moment, or for as long as others fill their pockets (`who_looks_on_comes`). -/
  | looksOn {s} (c : 0 < s.others) (n : s.owed = 0) (o : s.coming = 0) : Step s { s with others := s.others - 1, coming := 1 }
  /-- `wakes`. -/
  | asks {s} (c : 0 < s.others) : Step s (looks { s with others := s.others - 1 })
  /-- Whatever is done by somebody who looks once more afterwards: claims come in, those of the pocket among them or not, a task ends. -/
  | changes {s} (owed busy waits : Nat) (m : May) (p : Lies) (is : p = s.pocket ∨ p = .nothing) :
      Step s { s with owed, busy, waits, may := m, pocket := p, others := s.others + 1 }
  /-- A task begins to wait for another one (`waits`) or for something else (`lends`, whether it gives its seat up or not), or goes on after that (`goes_on`), or has ended (`answers`), or its session has (`lets_go_of`): what lies in the
  pocket is owed then, or it lay in another one's. -/
  | turns {s} (owed busy waits : Nat) (m : May) (p : Lies) (is : p = s.pocket ∨ p = .nothing) : Step s (looks { s with owed, busy, waits, may := m, pocket := p })
  /-- One that sleeps is told something, or its time is over: it gets up, and if it was the one that looks by the clock, none does for now. -/
  | getsUp {s} (b : 0 < s.sleepers) (w : Bool) : Step s { s with sleepers := s.sleepers - 1, others := s.others + 1, watches := w }
  /-- The system gives the thread that one has asked for. -/
  | gives {s} (c : 0 < s.coming) : Step s { s with refused := false }
  /-- It refuses that. Whoever asked for it has the lock, says that it doesn't come, and has yet to look into the pocket and at what's owed (`does`): -/
  | refuses {s} (c : 0 < s.coming) : Step s { s with coming := s.coming - 1, others := s.others + 1, lookers := s.lookers + 1, refused := true }
  /-- a task that computes takes that as it ends, unless one has lain down meanwhile; -/
  | refusedWaits {s} (o : 0 < s.others) (l : 0 < s.lookers) (r : s.refused = true) (b : 0 < s.busy) (z : s.sleepers = 0) (n : Nat) :
      Step s { empties s n with others := s.others - 1, lookers := s.lookers - 1 }
  /-- one has, or nobody computes any more: whoever asked for the thread looks once more. (With neither it's waited for, and if there's none in the end, the process ends.) -/
  | refusedLooks {s} (o : 0 < s.others) (l : 0 < s.lookers) (n : Nat) (m : May) : Step s (looks { empties s n with others := s.others - 1, lookers := s.lookers - 1, may := m })
  /-- Or it was for one who'd leave, as another thread would have a larger stack (FR21): that one stays, and comes back. -/
  | refusedMine {s} (l : 0 < s.lookers) (o : 0 < s.others) (n : Nat) : Step s { empties s n with lookers := s.lookers - 1 }
  /-- With the lock the worker gets this pocket, in which nothing lies, as its task begins or goes on after a wait (`has_a_pocket`). Whoever has said by then that he isn't on his way any more goes by how many pockets there were as he said it: so `n` of
  those that have yet to look do look into this one, and the others pass it over. -/
  | isGiven {s} (p : s.pocket = .nothing) (n : Nat) (some : n ≤ s.lookers) : Step s { s with lookers := n }
  /-- The worker puts a claim into its pocket (`owes`, `goes_on_with`), without the lock. -/
  | puts {s} (p : s.pocket = .nothing) : Step s { s with pocket := .new }
  /-- It asks after that who comes (`wakes`). Somebody does; -/
  | relies {s} (p : s.pocket = .new) (c : 0 < s.coming) : Step s { s with pocket := .relied }
  /-- or nobody did, and it sees to that with the lock, where somebody may come by then. Or another worker does so for its own pocket (`p` is what it was). -/
  | seesToIt {s} (p : Lies) (is : p = s.pocket ∨ s.pocket = .new ∧ p = .relied) (isFree : Bool) (n : Nat) (m : May) : Step s (seesTo { s with pocket := p } isFree n m)
  /-- Its task has ended, and it goes on with what lies there (`goes_on_with`). -/
  | goesOn {s} : Step s { s with pocket := .nothing }
  /-- One that looks on takes what lies there, and is on its way to the lock (`looks_once`). -/
  | isTaken {s} (c : 0 < s.coming) (p : s.pocket ≠ .nothing) : Step s { s with pocket := .nothing, owed := s.owed + 1 }
  /-- One that was on its way looks after that whether anybody comes (`looks_after`). Somebody does; -/
  | findsOne {s} (l : 0 < s.lookers) (c : 0 < s.coming) : Step s { s with lookers := s.lookers - 1 }
  /-- or nobody did, and nothing lies here; -/
  | findsNothing {s} (l : 0 < s.lookers) (p : s.pocket = .nothing) : Step s { s with lookers := s.lookers - 1 }
  /-- or something lies here, or in another pocket that it looks into before this one: it sees to that with the lock. -/
  | findsSome {s} (l : 0 < s.lookers) (isFree : Bool) (n : Nat) (m : May) : Step s (seesTo { s with lookers := s.lookers - 1 } isFree n m)
  /-- One that lies on the list of those that sleep by then, or was told something meanwhile (`slept` less are there), is on its way again itself, unless somebody is. With no seat free all that lies in pockets is owed first. (Or it passes this pocket
  over, `isGiven`, and has found something in another one.) -/
  | findsSomeAsleep {s} (l : Nat) (is : l = s.lookers ∨ l + 1 = s.lookers) (slept : Nat) (w isFree : Bool) (n : Nat) :
      Step s (if 0 < s.coming then { s with lookers := l }
              else { (if isFree then s else empties s n) with lookers := l, sleepers := s.sleepers - slept, watches := w, coming := 1 })

inductive Reachable : State → Prop where
  | start : Reachable {}
  | step {s s'} (h : Reachable s) (t : Step s s') : Reachable s'

theorem Does.pocket {s s' : State} (d : Does s s') : s'.pocket = s.pocket ∧ s'.lookers = s.lookers ∧ s'.coming = s.coming := by
  cases d <;> exact ⟨rfl, rfl, rfl⟩

/-- **Theorem.** In any order of these steps: as long as something is owed, a thread is on its way to the lock, or none may run, or only the clock allows one and one that sleeps looks by
it, or the system gives no thread, nobody sleeps, and a task computes, whose worker takes it as it ends. And as long as something lies in a worker's pocket, that one has yet to ask who comes, or somebody
does, or somebody who did has yet to look there. -/
theorem somebody_sees_to_it {s : State} (h : Reachable s) : Seen s ∧ PocketSeen s := by
  induction h with
  | start => exact ⟨.inl rfl, .inl (by decide)⟩
  | @step s s' _ t ih =>
    have ⟨owed, pocket⟩ := ih
    cases t with
    | comes c d => exact ⟨looks_sees _, PocketSeen.looks (.inr (.inr (Nat.succ_pos _)))⟩
    | other c m d =>
      have ⟨p, l, o⟩ := d.pocket
      refine ⟨looks_sees _, PocketSeen.looks ?_⟩
      unfold PocketSeen; rw [p, l, o]; exact pocket
    | asks => exact ⟨looks_sees _, PocketSeen.looks pocket⟩
    | looksOn => exact ⟨.inr (.inl Nat.one_pos), .inr (.inl Nat.one_pos)⟩
    | changes _ _ _ _ p is =>
      refine ⟨.inr (.inr (.inl (Nat.succ_pos _))), ?_⟩
      rcases is with is | is
      · subst is; exact pocket
      · subst is; exact .inl (by simp)
    | turns _ _ _ _ p is =>
      refine ⟨looks_sees _, PocketSeen.looks ?_⟩
      rcases is with is | is
      · subst is; exact pocket
      · subst is; exact .inl (by simp)
    | getsUp => exact ⟨.inr (.inr (.inl (Nat.succ_pos _))), pocket⟩
    | gives c => exact ⟨.inr (.inl c), pocket⟩
    | refuses => exact ⟨.inr (.inr (.inl (Nat.succ_pos _))), .inr (.inr (Nat.succ_pos _))⟩
    | refusedWaits _ _ r b z => exact ⟨.inr (.inr (.inr (.inr (.inr ⟨r, b, z⟩)))), .inl (by simp [empties])⟩
    | refusedLooks => exact ⟨looks_sees _, PocketSeen.looks (.inl (by simp [empties]))⟩
    | refusedMine _ o => exact ⟨.inr (.inr (.inl o)), .inl (by simp [empties])⟩
    | isGiven p => exact ⟨owed, .inl (by simp [p])⟩
    | puts => exact ⟨owed, .inl (by simp)⟩
    | relies _ c => exact ⟨owed, .inr (.inl c)⟩
    | seesToIt => exact seesTo_sees _ _ _
    | goesOn => exact ⟨owed, .inl (by simp)⟩
    | isTaken c => exact ⟨.inr (.inl c), .inl (by simp)⟩
    | findsOne _ c => exact ⟨owed, .inr (.inl c)⟩
    | findsNothing _ p => exact ⟨owed, .inl (by simp [p])⟩
    | findsSome => exact seesTo_sees _ _ _
    | findsSomeAsleep =>
      split
      · rename_i c; exact ⟨.inr (.inl c), .inr (.inl c)⟩
      · exact ⟨.inr (.inl Nat.one_pos), .inr (.inl Nat.one_pos)⟩

/-- **Theorem.** Once no thread is on its way any more, nobody has yet to look, and the worker has asked, its pocket is empty, and nothing that may run is owed, unless the system gives no thread for it. -/
theorem nothing_is_left {s : State} (h : Reachable s) (c : s.coming = 0) (o : s.others = 0) (l : s.lookers = 0) (p : s.pocket ≠ .new) :
    s.pocket = .nothing ∧ (s.owed = 0 ∨ s.may = .never ∨ s.may = .later ∧ s.watches = true ∨ s.refused = true ∧ 0 < s.busy ∧ s.sleepers = 0) := by
  have ⟨owed, pocket⟩ := somebody_sees_to_it h
  constructor
  · rcases pocket with h | h | h
    · cases e : s.pocket with
      | nothing => rfl
      | new => exact absurd e p
      | relied => exact absurd e h
    · omega
    · omega
  · rcases owed with h | h | h | h | h | h
    · exact .inl h
    · omega
    · omega
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **Control.** If whoever goes on after a wait didn't look (as was written first), something could be left that only the clock allows, and nobody would look by it: one that waits takes
its seat back, which it may lose again to what's owed after a second (FR77). -/
theorem bug_who_goes_on_does_not_look : ∃ s, Reachable s ∧ ¬ Seen { s with busy := s.busy + 1, waits := s.waits - 1, may := .later } := by
  have h := Reachable.start.step (.changes 1 1 1 .never .nothing (.inl rfl))
  have h := h.step (.asks (by decide))
  exact ⟨_, h, by simp [Seen, looks]⟩

/-- **Control.** If nobody asked again after the system has refused a thread (as was written first), one could sleep beside something that may run: it had lain down while the thread was
asked for, and whoever gave a seat up then had found that thread on its way. -/
theorem bug_nobody_asks_after_a_refusal : ∃ s, Reachable s ∧ 0 < s.coming ∧ 0 < s.busy ∧ 0 < s.sleepers ∧ ¬ Seen { s with coming := s.coming - 1, refused := true } := by
  have h := Reachable.start.step (.changes 1 2 0 .now .nothing (.inl rfl))
  have h := h.step (.changes 1 1 0 .never .nothing (.inl rfl))
  have h := h.step (.changes 1 1 0 .now .nothing (.inl rfl))
  have h := h.step (.asks (by decide))
  have h := h.step (.other (by decide) .never (.sleeps (.inr (by decide))))
  have h := h.step (.changes 1 1 0 .now .nothing (.inl rfl))
  have h := h.step (.asks (by decide))
  have h := h.step (.asks (by decide))
  exact ⟨_, h, by decide, by decide, by decide, by simp [Seen, looks]⟩

/-- One has put a claim into its pocket and has asked, while another one was on its way. -/
theorem relied_on_one : Reachable { coming := 1, pocket := .relied } := by
  have h := Reachable.start.step (.changes 0 0 0 .never .nothing (.inl rfl))
  have h := h.step (.looksOn (by decide) rfl rfl)
  have h := h.step (.puts rfl)
  exact h.step (.relies rfl (by decide))

/-- **Control.** If whoever was on its way and took a claim, or slept, didn't look into the pockets after it has said that it doesn't come (as was written first), a claim would lie there, and nobody would come for it: its
worker's task may never end. -/
theorem bug_nobody_looks_after_coming : ∃ s, Reachable s ∧ 0 < s.coming ∧ ¬ PocketSeen { s with coming := s.coming - 1 } :=
  ⟨_, relied_on_one, by decide, by simp [PocketSeen]⟩

/-- **Control.** Nor is it enough to empty the pockets first and to say after that that one less comes (as was written first where the system refuses a thread): between the two a worker puts a claim into the pocket that was empty as it was
looked into, asks, and relies on the thread that doesn't come. -/
theorem bug_says_it_after_the_pockets_were_emptied :
    ∃ s s' s'', Reachable s ∧ 0 < s.coming ∧ Step (empties s 0) s' ∧ Step s' s'' ∧ ¬ PocketSeen { s'' with coming := s''.coming - 1 } := by
  have h := Reachable.start.step (.changes 0 0 0 .never .nothing (.inl rfl))
  have h := h.step (.looksOn (by decide) rfl rfl)
  exact ⟨_, _, _, h, by decide, .puts rfl, .relies rfl (by decide), by simp [PocketSeen, empties]⟩

/-- **Control.** If whoever was on his way went by how many pockets there were before that hold of the lock, when he was asked for say, he would pass one over that was given out since and whose worker has relied on him: nobody else would look there. -/
theorem bug_counts_the_pockets_before_it_says_so : ∃ s, Reachable s ∧ 0 < s.lookers ∧ ¬ PocketSeen { s with lookers := s.lookers - 1 } := by
  have h := relied_on_one.step (.comes (by decide) (.sleeps (.inl rfl)))
  exact ⟨_, h, by decide, by simp [PocketSeen, looks]⟩

/-- **Control.** And if one that lies on the list of those that sleep, and finds something in a pocket, got up only where nobody had told it anything meanwhile (as was written first), that would lie there: it has done with its look, and what it
was told is something else. -/
theorem bug_who_was_told_something_forgets_the_pocket : ∃ s, Reachable s ∧ 0 < s.lookers ∧ s.coming = 0 ∧ 0 < s.others ∧ ¬ PocketSeen { s with lookers := s.lookers - 1 } := by
  have h := relied_on_one.step (.comes (by decide) (.sleeps (.inl rfl)))
  have h := h.step (.getsUp (by decide) false)
  exact ⟨_, h, by decide, by decide, by decide, by simp [PocketSeen, looks]⟩

/-! ## Whoever has come doesn't go round and round

That somebody is on his way is enough above. So it has to be shown that he gets somewhere: one that finds something in a pocket once he lies on the list goes round once more (`findsSomeAsleep`), and the pocket's worker may run its task for good. -/

/-- What one that has come goes by while nobody else does anything. -/
structure Round where
  owed : Nat
  /-- How many pockets are full. -/
  pockets : Nat
  /-- How many seats there are that nobody has and that none is kept for: `next` lets him have what's owed if there's one, and `has_one_free` asks whether there's one more than what's owed. -/
  free : Nat
  /-- He has looked on for a moment (`Mine::has_looked`). -/
  looked : Bool

inductive Ends where
  | runs
  | sleeps
deriving DecidableEq

/-- One round of `gets`, from the lock to the next time that he comes to it. `empties`: with no seat free he puts what lies in pockets among what's owed before he goes round once more. -/
def Round.next (empties : Bool) (r : Round) : Round ⊕ Ends :=
  if 0 < r.owed ∧ 0 < r.free then .inr .runs
  else if r.owed = 0 ∧ r.looked = false then
    -- he looks on, and takes what lies there
    if 0 < r.pockets then .inl { r with owed := 1, pockets := r.pockets - 1, looked := true } else .inl { r with looked := true }
  else if 0 < r.pockets then
    -- he lies on the list, and finds it there
    if empties = true ∧ r.free ≤ r.owed then .inl { r with owed := r.owed + r.pockets, pockets := 0, looked := false } else .inl { r with looked := false }
  else .inr .sleeps

/-- How much is still to do. -/
def Round.toDo (r : Round) : Nat := 3 * r.pockets + if r.looked = decide (0 < r.pockets) then 1 else 0

/-- **Theorem.** Each round brings him nearer to a claim or to his sleep, so there are only so many. -/
theorem each_round_gets_on {r r' : Round} (h : r.next true = .inl r') : r'.toDo < r.toDo := by
  obtain ⟨owed, pockets, free, looked⟩ := r
  simp only [Round.next] at h
  split at h
  · cases h
  rename_i no
  split at h
  · rename_i o
    obtain ⟨rfl, rfl⟩ : owed = 0 ∧ looked = false := o
    split at h <;> cases h
    · simp only [Round.toDo]; (repeat' split) <;> omega
    · rename_i p
      obtain rfl : pockets = 0 := by omega
      simp [Round.toDo]
  rename_i o
  split at h
  · rename_i p
    split at h <;> cases h
    · simp only [Round.toDo]; (repeat' split) <;> omega
    · rename_i f
      have free : ¬ free ≤ owed := fun h => f ⟨trivial, h⟩
      obtain rfl : owed = 0 := by omega
      obtain rfl : looked = true := by cases looked with
        | true => rfl
        | false => exact absurd ⟨rfl, rfl⟩ o
      simp [Round.toDo, p]
  · cases h

/-- **Control.** If he left what lies in a pocket there (as was written first), he'd find the same each time: with no seat free, and something that's owed, for as long as that pocket's worker runs its task. -/
theorem bug_he_goes_round_for_ever : ∃ r : Round, r.next false = .inl r := ⟨⟨1, 1, 0, false⟩, rfl⟩

/-! ## Whoever looks on comes to the lock once something stays in a pocket

One that looks on is on his way all the while (`looksOn`), and others rely on him. But he goes on with that for as long as pockets are filled and emptied, for good beside a chain of small tasks that has no end. So it has to be shown that he finds what's
put into any pocket meanwhile, also into one that was given out since he began. -/

/-- What he meets at one look after the other. -/
structure Looks where
  /-- How many pockets he looks into (`Pool::so_many`). -/
  many : Nat → Nat
  /-- Which claim lies there, by its number (`Pocket::turn`: another one each time that somebody puts one there), if one does. -/
  lies : Nat → Nat → Option Nat

/-- `looks_once`, again and again: one that's there at the look `t` and at the next one makes him take a claim, that one or one before it, and he comes to the lock with that. -/
def Looks.comesAfter (l : Looks) (t : Nat) : Prop := ∃ k c, k < l.many t ∧ k < l.many (t + 1) ∧ l.lies t k = some c ∧ l.lies (t + 1) k = some c

/-- **Theorem.** What stays in a pocket makes him come at the second look at the latest, whatever the others do. (`there`: whoever gets a pocket says how many there are by then in the same hold of the lock, and puts something there after that.) -/
theorem who_looks_on_comes {l : Looks} {k c : Nat} (from_ : Nat) (there : ∀ t, from_ ≤ t → k < l.many t) (stays : ∀ t, from_ ≤ t → l.lies t k = some c) : l.comesAfter from_ :=
  ⟨k, c, there _ (Nat.le_refl _), there _ (Nat.le_succ _), stays _ (Nat.le_refl _), stays _ (Nat.le_succ _)⟩

/-- **Control.** If he went by how many there were when he began (as was written first), he'd never come: a chain of small tasks has the first pocket, with another claim at each look, and the second one was given out since. What lies there stays there. -/
theorem bug_looks_into_as_many_as_there_were : ∃ l : Looks, (∀ t, l.many t = l.many 0) ∧ (∀ t, l.lies t 1 = some 0) ∧ ∀ t, ¬ l.comesAfter t := by
  refine ⟨⟨fun _ => 1, fun t k => if k = 0 then some t else some 0⟩, fun _ => rfl, fun _ => rfl, fun t ⟨k, c, a, _, h, h'⟩ => ?_⟩
  obtain rfl : k = 0 := by simpa using a
  simp at h h'
  omega

/-! ## A program by itself gets a thread for each task that has begun

Where every seat that's taken is one session's, and its queue lets no more tasks run than there are seats, no claim of its may wait for a task that ends: in Lean's runtime each of them has a worker, so any other task may wait for it, without a word to the
runtime. More run than there are seats once tasks come back from a wait. So where no seat is free `All::has_seat` has to say yes, unless enough workers come for the claims by themselves: those whose task has ended, for the queue, and that have yet to say so here. How many
these are it doesn't know. It takes those that sit here, and the claims, less all that run for the queue (`Queue::running`), and that's never too many. -/

/-- All that's at one queue's tasks at the moment at which `Queue::running` is read, with the workers' lock held. -/
structure Its where
  /-- Workers whose tasks run. -/
  runs : Nat := 0
  /-- Those whose task has ended, or begins to wait, and that have nothing to go on with: each of them comes to the lock, whatever is said here. -/
  comes : Nat := 0
  /-- Those whose task has ended, and that have the next one in their hands: they may go on with it, without the lock. -/
  own : Nat := 0
  /-- Or in their pockets. -/
  pocket : Nat := 0
  /-- Or one here and one there. -/
  both : Nat := 0
  /-- What lies in the pockets of those whose tasks run. -/
  pockets : Nat := 0
  /-- What nobody has yet (`Row::claims`). -/
  claims : Nat := 0
  /-- What somebody is about to put there, or into a pocket. -/
  under_way : Nat := 0
  /-- Tasks that run for the queue, and whose workers don't sit here: they go on after a wait and have yet to say so (`goes_on`), or they begin one and have said so here first (`lends`). -/
  back : Nat := 0

/-- `Queue::sit`: whose task runs, as far as it's known here. -/
def Its.sit (s : Its) : Nat := s.runs + s.comes + s.own + s.pocket + s.both
/-- `Queue::running`: each task that has begun, and has neither ended nor waits. -/
def Its.running (s : Its) : Nat := s.runs + s.own + s.pocket + 2 * s.both + s.pockets + s.claims + s.under_way + s.back

/-- `All::has_seat`, where no seat is free, says no. -/
def Its.saysNo (s : Its) : Prop := (s.claims : Int) ≤ max ((s.sit + s.claims : Int) - s.running) 0

/-- **Theorem.** It says no only where for each claim a worker comes, whatever the others do. (So the last one that comes is told yes if there's still a claim.) -/
theorem says_no_only_where_enough_come {s : Its} (no : s.saysNo) : s.claims ≤ s.comes := by
  unfold Its.saysNo Its.sit Its.running at no; omega

/-- **Theorem.** And where no more run than may, it does say no: so no thread is made or woken beyond the seats. (`taken` have a seat, and each of those sits here.) -/
theorem says_no_where_no_more_run_than_may {s : Its} {most seats taken : Nat} (its_own : most ≤ seats) (full : seats ≤ taken) (sit : taken ≤ s.sit) (may : s.running ≤ most) : s.saysNo := by
  unfold Its.saysNo; omega

/-- **Control.** If what lies in pockets were counted beside the claims (as was written first), it would say no where nobody comes: one that has ended its task goes on with what's in its pocket, one that has come back from a wait runs, and the claim lies there as long as
those two run. -/
theorem bug_the_pockets_are_counted : ∃ s : Its, (s.claims : Int) ≤ max ((s.sit + s.claims + (s.pocket + s.both + s.pockets) : Int) - s.running) 0 ∧ 0 < s.claims ∧ s.comes = 0 :=
  ⟨{ runs := 1, pocket := 1, claims := 1 }, by decide, by decide, rfl⟩

/-! ## Who goes on without asking

A worker whose task has ended, and which has claimed the next one of its queue with that, goes on at once where nobody has to ask (`Pool::may_go_on`, by `is_tight`). So whatever waits for a seat, or for a
thread, must be known there. -/

/-- What a hold of the lock leaves, in numbers: the claims that no thread has, the modules for which a seat is kept, those that come, and the tasks with a seat. -/
structure Numbers where
  owed : Nat
  kept : Nat
  coming : Nat
  taken : Nat
  seats : Nat

/-- `Pool::says`: whoever ends a task has to ask. -/
def Numbers.isTight (n : Numbers) : Prop := 0 < n.owed ∧ n.coming = 0 ∨ 0 < n.owed + n.kept ∧ n.seats < n.taken + (n.owed + n.kept)

/-- Where `All::has_seat` says no: there's no seat, or those that are left are kept for others. (That it says yes in other cases, too, changes nothing here.) -/
def Numbers.noSeat (n : Numbers) : Prop := n.seats ≤ n.taken ∨ 0 < n.kept ∧ n.seats ≤ n.taken + n.kept

/-- **Theorem.** If a claim waits for a seat, whoever ends a task asks, and gives its seat up by that. -/
theorem who_ends_a_task_asks {n : Numbers} (o : 0 < n.owed) (no : n.noSeat) : n.isTight := by
  unfold Numbers.noSeat at no; unfold Numbers.isTight; omega

/-- **Theorem.** If a claim has nobody who comes for it, whoever ends a task asks, too. -/
theorem who_ends_a_task_asks_for_one_that_nobody_comes_for {n : Numbers} (o : 0 < n.owed) (c : n.coming = 0) : n.isTight := .inl ⟨o, c⟩

/-- **Theorem.** And where nobody has to ask, there's a seat for each claim and for each module that one is kept for, and a thread that comes: so whoever goes on takes nobody's. -/
theorem who_goes_on_takes_nobodys_seat {n : Numbers} (no : ¬ n.isTight) : n.owed + n.kept = 0 ∨ n.taken + n.owed + n.kept ≤ n.seats ∧ (0 < n.owed → 0 < n.coming) := by
  unfold Numbers.isTight at no; omega

end TaskWakeups

#print axioms TaskWakeups.looks_sees
#print axioms TaskWakeups.looks_pocket
#print axioms TaskWakeups.PocketSeen.looks
#print axioms TaskWakeups.seesTo_sees
#print axioms TaskWakeups.Does.pocket
#print axioms TaskWakeups.somebody_sees_to_it
#print axioms TaskWakeups.nothing_is_left
#print axioms TaskWakeups.bug_who_goes_on_does_not_look
#print axioms TaskWakeups.bug_nobody_asks_after_a_refusal
#print axioms TaskWakeups.relied_on_one
#print axioms TaskWakeups.bug_nobody_looks_after_coming
#print axioms TaskWakeups.bug_says_it_after_the_pockets_were_emptied
#print axioms TaskWakeups.bug_counts_the_pockets_before_it_says_so
#print axioms TaskWakeups.bug_who_was_told_something_forgets_the_pocket
#print axioms TaskWakeups.each_round_gets_on
#print axioms TaskWakeups.bug_he_goes_round_for_ever
#print axioms TaskWakeups.who_looks_on_comes
#print axioms TaskWakeups.bug_looks_into_as_many_as_there_were
#print axioms TaskWakeups.says_no_only_where_enough_come
#print axioms TaskWakeups.says_no_where_no_more_run_than_may
#print axioms TaskWakeups.bug_the_pockets_are_counted
#print axioms TaskWakeups.who_ends_a_task_asks
#print axioms TaskWakeups.who_ends_a_task_asks_for_one_that_nobody_comes_for
#print axioms TaskWakeups.who_goes_on_takes_nobodys_seat

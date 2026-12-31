/-!
# What the end of a process waits for (spec 044 FR53)

A process of slean's whose program has returned waits until its tasks have run, and Lake until its modules have, but not until a
thread has freed what it holds. So nobody joins the threads any more: under a lock it's noted of each of the task manager's workers that it has left its
work for good, Lake counts the places that it has given to modules, and the end goes by those counts. This file proves for any number of threads and
tasks, and any order of their steps, from the moment on that the end has begun, what has run when that's over, and that it comes to an end if the tasks do.

**The task manager's threads** (`Workers`). Once the end has begun Lean's runtime makes no worker any more, and each of its workers that finds nothing queued leaves for good (spec 010 FR110). slean's
threads aren't those workers, and may be more: one that finds nothing that has begun leaves though tasks are queued, for these are for the workers of Lean's whose task ends. So
* for each task that has begun in Lean's runtime a thread is on its way, so it waits for no other task's end (`each_has_a_thread`): a program hung where that wasn't so, whose tasks wait for each other. One that lies in a worker's pocket comes among
  the others soon (`proofs/TaskWakeups.lean`), whatever that worker's own task does;
* once no thread is alive any more, each task that has begun in Lean's runtime has run (`nobody_works`);
* what's queued then was queued after the last of Lean's workers had left, so there's none for it in Lean's runtime either (`what_is_left_came_too_late`);
* until then one of the threads has something to do (`a_worker_goes_on`), and that brings the end nearer, but where a task's end sets others free (`each_step_brings_it_nearer`).

**Lake's modules** (`Lake`) are pieces of work (spec 010 FR116), as many as it has places for them: each does the first module that waits, and gives its
place to the next one that waits. (What a module left is freed by pieces of their own, of which nobody here knows: spec 044 FR47.) Once each place is given
back no module starts (`no_module_starts`); until then one of the pieces has something to do, for a thread of slean's or for whoever waits
(`a_piece_goes_on`). What waits still when it's over was handed in after the last place had been given back, by code that goes on beside
(`what_is_left_came_too_late`). And whoever waits for the end doesn't sleep beside it (`nobody_sleeps_beside_the_end`), though they let go of the lock
between the question and the sleep, to do what nobody comes for: they sleep only if nobody has told them anything since, and what they're told is counted
for that. Where it isn't, the last place can be given back there, and they sleep for good (`bug_what_is_told_is_not_counted`).

A step is what a thread does with the lock held. The tasks here are of one session: when a process ends that has run modules, theirs have ended, or nobody waits for what's left of them (`shutdown`,
`left_over`). Those with a thread of their own aren't here: the end waits for them after this, by their number. One of Lake's pieces whose module the system refused a thread (spec 031 FR144) is at work
until that module has run again: it waits for a slot meanwhile, which another one's end gives it.

What the hold of the lock in which the end begins leaves is taken as given (`Workers.Start`): `Pool::ends` wakes each thread that sleeps, and starts one if something is owed and nobody comes; and each of Lean's workers
that had nothing to do has taken a queued task or left (`Queue::ends`), so if any is still queued, all of them have one. A thread may have been about to leave for another one with a larger stack (FR21), which it had seen started by then: it leaves in
the end's time, whatever is owed, and looks once more for that. Where the system gives no thread, and nobody computes, the process ends with an error (FR91); if somebody does,
the task waits for a thread whose own has ended.

| here | in the code | as read |
|---|---|---|
| `Workers.takes`, `leaves`: what a thread that asks is told | `engines/slean-rt-core/src/task_workers.rs` `Pool::gets` | `00fbf233` |
| `Workers.leaves`, `leavesForAnother` | `engines/slean-rt-core/src/task_workers.rs` `Pool::leaves_for_good` | `a4727bb4` |
| `Workers.owes` | `engines/slean-rt-core/src/task_workers.rs` `Pool::sees_to_pockets` | `cee26708` |
| `Workers.owes`: all pockets, before one that finds nothing leaves | `engines/slean-rt-core/src/task_workers.rs` `Pool::empties` | `22f96cb2` |
| `Workers.ends`, for each one that has asked by then: what it `had` in its pocket is owed | `engines/slean-rt-core/src/task_workers.rs` `Pool::answers` | `f9338d0e` |
| `Workers.goesOn` | `engines/slean-rt-core/src/task_workers.rs` `Pool::goes_on_with` | `cc09d0d2` |
| `Workers.looks` | `engines/slean-rt-core/src/task_workers.rs` `Pool::looks_in` | `56e822c2` |
| `Workers.takes`, `leaves`: once the end has begun, nothing is held back | `engines/slean-rt-core/src/task_workers.rs` `All::next` | `6c74ba77` |
| `Workers.ends`: the worker of Lean's whose task has ended takes a queued one | `engines/slean-rt-core/src/task_queue.rs` `Queue::hands` | `fc4fae25` |
| `Workers.ends`: for whom queued tasks are; none is made any more | `engines/slean-rt-core/src/task_queue.rs` `Queue::claims` | `5a5ea388` |
| `Workers.Start.busy`; whoever has no task has left | `engines/slean-rt-core/src/task_queue.rs` `Queue::ends` | `1ffe3933` |
| `Workers.Start.busy` | `engines/slean-rt-core/src/task_queue.rs` `Queue::is_over` | `fe0f005b` |
| `Workers.Start.served` | `engines/slean-rt-core/src/task_workers.rs` `Pool::ends` | `da1b17f3` |
| a thread asks until it's told to end, and takes nothing after that | `engines/slean-rt-core/src/task.rs` `TaskManager::serves` | `598fd259` |
| the end goes by `alive` | `engines/slean-rt-core/src/task_workers.rs` `Pool::waits_for_all` | `d5ae7e2b` |
| the end | `engines/slean-rt-core/src/task.rs` `TaskManager::shutdown` | `77b29a34` |
| `Lake.hands_in`: a module takes a place with it, if one is free and the end hasn't begun | `ports/slean-lake/src/build/lake_workers.rs` `enqueue` | `2529f90b` |
| `Lake.takes`, `findsNone`: the first that waits is taken off the list, if there's one; `ends`: its module is done | `ports/slean-lake/src/build/lake_workers.rs` `at_one` | `45fe3e08` |
| `Lake.leaves`: the place goes to the next one, or is given back where none waits, and that's told | `ports/slean-lake/src/build/lake_workers.rs` `OnesPlace::drop` | `478c6981` |
| the next one's piece lies in the queue, and that's told | `ports/slean-lake/src/build/lake_workers.rs` `begins_one` | `aae39c3f` |
| what's told is counted | `ports/slean-lake/src/build/lake_workers.rs` `State::tells` | `8b7fdf0f` |
| `Lake.Over`: the end goes by it, and sleeps only if nothing was told since it looked | `ports/slean-lake/src/build/lake_workers.rs` `wait_for_all` | `0aa5c62c` |
-/

namespace EndWithoutFreeing

namespace Workers

/-- The threads, by what they do, and the tasks. -/
structure State where
  /-- Queued, and nobody has claimed it. -/
  queued : Nat
  /-- It has begun in Lean's runtime, and no thread has it yet (a claim in `All::rows`). -/
  owed : Nat
  /-- The same, but it lies in the pocket of a worker whose task runs (`Pocket`). As long as it does, that one has yet to ask who comes for it, or somebody is on his way, or somebody who was has yet to look there
  (`proofs/TaskWakeups.lean`, `somebody_sees_to_it`): each of them puts it among those that are owed, now that no seat is held back. -/
  pockets : Nat
  /-- The threads on their way to the workers' lock: new ones, those that were woken, and those that have done something else before they ask. -/
  comes : Nat
  /-- Those that run a task. -/
  works : Nat
  /-- Those that were about to leave as the end began, each for another one with a larger stack (spec 010 FR21). -/
  larger : Nat
  /-- Those that have left for good, and free what they hold. -/
  past : Nat
  /-- How many tasks have ended. (For the theorems, as the next two are.) -/
  over : Nat
  /-- How many threads were ever started. -/
  started : Nat
  /-- How many tasks were queued since none of Lean's workers is there any more. -/
  late : Nat

/-- How many of Lean's workers are still there: each has a task, for whoever had none has left. -/
def State.leans (s : State) : Nat := s.works + s.owed + s.pockets
/-- `All::alive`: the end waits until it's 0 (`waits_for_all`). -/
def State.alive (s : State) : Nat := s.comes + s.works + s.larger
/-- All tasks that there are, those that have ended among them. -/
def State.tasks (s : State) : Nat := s.queued + s.owed + s.pockets + s.works + s.over

/-- What the hold of the lock leaves in which the end begins: `Pool::ends` wakes all that sleep, and looks once more for what's owed; `Queue::ends` lets begin what those of Lean's workers take that have
nothing to do. -/
structure Start (s : State) : Prop where
  served : 0 < s.owed → 0 < s.comes
  its : s.pockets ≤ s.works
  busy : 0 < s.queued → 0 < s.leans
  late : s.late = 0

/-- `looks`, at the end of each hold of the lock: if something is owed and nobody comes, a thread is started (none sleeps any more). -/
def looks (s : State) : State := if 0 < s.owed ∧ s.comes = 0 then { s with comes := 1, started := s.started + 1 } else s

/-- What one of these threads does once the end has begun. -/
inductive Own : State → State → Prop where
  | takes {s} (c : 0 < s.comes) (o : 0 < s.owed) :
      Own s (looks { s with comes := s.comes - 1, works := s.works + 1, owed := s.owed - 1 })
  /-- What lies in a pocket is owed from now on. -/
  | owes {s} (p : 0 < s.pockets) : Own s (looks { s with pockets := s.pockets - 1, owed := s.owed + 1 })
  /-- Its task has ended: `kept` that waited for that are queued, `dead` of the queued ones are dropped, and Lean's worker takes the next one, which this thread runs or somebody else, and so it is with the one
  that this thread `had` in its pocket. -/
  | ends {s} (w : 0 < s.works) (kept dead had : Nat) (h : had ≤ s.pockets) (its : s.pockets - had ≤ s.works - 1) :
      Own s { s with works := s.works - 1, comes := s.comes + 1, over := s.over + 1, pockets := s.pockets - had
                     owed := s.owed + min 1 (s.queued + kept - dead) + had, queued := s.queued + kept - dead - 1 }
  /-- The same, and it goes on at once with the one in its pocket, where the next one of Lean's worker lies then (`goes_on_with`). -/
  | goesOn {s} (w : 0 < s.works) (p : 0 < s.pockets) (kept dead : Nat) :
      Own s { s with over := s.over + 1, pockets := s.pockets - 1 + min 1 (s.queued + kept - dead), queued := s.queued + kept - dead - 1 }
  /-- Nothing is owed: it leaves, whatever is queued. -/
  | leaves {s} (c : 0 < s.comes) (o : s.owed = 0) : Own s { s with comes := s.comes - 1, past := s.past + 1 }
  /-- One that was about to leave as the end began does so whatever is owed, and looks once more. -/
  | leavesForAnother {s} (l : 0 < s.larger) : Own s (looks { s with larger := s.larger - 1, past := s.past + 1 })

/-- What happens: one of them does something, or somebody queues a task: one that runs, one with a thread of its own, or the event loop. A task that waits for another one has one more of Lean's
workers for that time: that one is made no more, so nothing begins by it. -/
inductive Step : State → State → Prop where
  | own {s s'} (t : Own s s') : Step s s'
  | queue {s} : Step s { s with queued := s.queued + 1, late := if s.leans = 0 then s.late + 1 else s.late }

inductive Reachable (s₀ : State) : State → Prop where
  | start : Reachable s₀ s₀
  | step {s s'} (h : Reachable s₀ s) (t : Step s s') : Reachable s₀ s'

structure Inv (s : State) : Prop where
  /-- For what's owed a thread is on its way. -/
  served : 0 < s.owed → 0 < s.comes
  /-- What lies in a pocket, lies in that of one whose task runs. -/
  its : s.pockets ≤ s.works
  none_late : 0 < s.leans → s.late = 0
  all_late : s.leans = 0 → s.queued = s.late

theorem inv {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) : Inv s := by
  induction h with
  | start =>
    refine ⟨b.served, b.its, fun _ => b.late, fun z => ?_⟩
    have := b.busy; have := b.late; omega
  | @step s s' _ t ih =>
    obtain ⟨served, its, none_late, all_late⟩ := ih
    cases t with
    | queue =>
      refine ⟨served, its, fun p => ?_, fun z => ?_⟩
      · show (if s.leans = 0 then s.late + 1 else s.late) = 0
        have p : 0 < s.leans := p
        rw [ite_eq_right (Nat.ne_of_gt p)]; exact none_late p
      · show s.queued + 1 = if s.leans = 0 then s.late + 1 else s.late
        have z : s.leans = 0 := z
        rw [ite_eq_left z, all_late z]
    | own t =>
      cases t with
      | takes | owes | leavesForAnother =>
        unfold looks
        split <;> constructor <;> simp only [State.leans] at * <;> omega
      | ends | goesOn | leaves => constructor <;> simp only [State.leans] at * <;> omega

/-- **Theorem.** For a task that has begun in Lean's runtime, and that no thread has yet, one is on its way, whatever those that run do: one of them may wait for it. -/
theorem each_has_a_thread {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) : 0 < s.owed → 0 < s.comes := (inv b h).served

/-- **Theorem.** Once no thread is alive any more, none that has begun in Lean's runtime is left. -/
theorem nobody_works {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) (none : s.alive = 0) : s.works = 0 ∧ s.comes = 0 ∧ s.owed = 0 ∧ s.pockets = 0 := by
  have i := inv b h
  have := i.served; have := i.its
  simp only [State.alive] at none
  omega

/-- **Theorem.** What's still queued then was queued after the last of Lean's workers had left. -/
theorem what_is_left_came_too_late {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) (none : s.alive = 0) : s.queued = s.late := by
  have w := nobody_works b h none
  exact (inv b h).all_late (by simp only [State.leans]; omega)

/-- **Theorem.** When the last of Lean's workers leaves, nothing is queued: whatever was before has begun, and by `nobody_works` has run. -/
theorem nothing_is_left {s s' : State} (t : Step s s') (before : 0 < s.leans) (now : s'.leans = 0) : s'.queued = 0 := by
  cases t with
  | queue => simp only [State.leans] at *; omega
  | own t =>
    cases t with
    | takes | owes | leavesForAnother => unfold looks at *; split at now <;> simp only [State.leans] at * <;> omega
    | ends | goesOn | leaves => simp only [State.leans] at * <;> omega

/-- **Theorem.** As long as one is alive, one has something to do. -/
theorem a_worker_goes_on {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) (some : 0 < s.alive) : ∃ s', Own s s' := by
  have its := (inv b h).its
  simp only [State.alive] at some
  by_cases l : 0 < s.larger
  · exact ⟨_, .leavesForAnother l⟩
  by_cases w : 0 < s.works
  · by_cases p : 0 < s.pockets
    · exact ⟨_, .goesOn w p 0 0⟩
    · exact ⟨_, .ends w 0 0 0 (by omega) (by omega)⟩
  · by_cases o : 0 < s.owed
    · exact ⟨_, .takes (by omega) o⟩
    · exact ⟨_, .leaves (by omega) (by omega)⟩

/-- How much is still to do if nothing more is queued: `ends` of a task that sets nothing free makes it less, and so do the others. -/
def State.toDo (s : State) : Nat := 4 * (s.queued + s.owed) + 6 * s.pockets + 3 * s.works + s.comes + 2 * s.larger + if s.owed = 0 ∨ 0 < s.comes then 0 else 1

/-- **Theorem.** So it comes to an end if the tasks do: each thing that one of the threads does brings it nearer, but where a task's end sets more free than it takes. -/
theorem each_step_brings_it_nearer {s₀ s s' : State} (b : Start s₀) (h : Reachable s₀ s) (t : Own s s') (no_more : s'.tasks ≤ s.tasks) :
    s'.toDo < s.toDo := by
  have i := inv b h
  have := i.served; have := i.its
  cases t with
  | takes | owes | leavesForAnother => unfold looks State.toDo; split <;> simp only [] at * <;> (repeat' split) <;> omega
  | ends | goesOn => unfold State.toDo; simp only [State.tasks] at *; (repeat' split) <;> omega
  | leaves c o => unfold State.toDo; simp only []; (repeat' split) <;> omega

/-- **Control.** If a thread left only when nothing is queued, the process would never end where a task comes too late: Lean's workers have left, and nobody takes it. (`late_queues`: `main` returns, and
then a task with a thread of its own queues one. With stock Lean the process ends.) -/
theorem bug_whoever_leaves_waits_for_the_queue :
    ∃ s₀ s, Start s₀ ∧ Reachable s₀ s ∧ 0 < s.alive ∧ 0 < s.queued ∧ ∀ s', Own s s' → s'.past = s.past + 1 := by
  refine ⟨⟨0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, _, ⟨by decide, by decide, by decide, rfl⟩, .step .start .queue, by decide, by decide, fun s' t => ?_⟩
  cases t with
  | takes _ o => exact absurd o (by decide)
  | owes p => exact absurd p (by decide)
  | ends w | goesOn w => exact absurd w (by decide)
  | leavesForAnother l => exact absurd l (by decide)
  | leaves => rfl

/-- **Control.** If nobody looked for what's owed as the end begins, all that can happen is that a task that runs ends; and if that one waits for the owed one, nothing does. -/
theorem bug_nobody_looks_at_the_end : ∃ s₀ : State, ¬ Start s₀ ∧ 0 < s₀.owed ∧ ∀ s', Own s₀ s' → s'.works < s₀.works := by
  refine ⟨⟨0, 1, 0, 0, 1, 0, 0, 0, 1, 0⟩, fun b => absurd (b.served (by decide)) (by decide), by decide, fun s' t => ?_⟩
  cases t with
  | takes c | leaves c => exact absurd c (by decide)
  | owes p | goesOn _ p => exact absurd p (by decide)
  | ends => exact Nat.one_pos
  | leavesForAnother l => exact absurd l (by decide)

end Workers

namespace Lake

/-- What the thread does that waits for the build's end. -/
inductive End where
  /-- It has the lock, and asks whether it's over. -/
  | asks
  /-- It wasn't, when `said` was this. It has let go of the lock, and does what nobody comes for. -/
  | looks (said : Nat)
  | sleeps
  | isOver
deriving DecidableEq

/-- The modules that wait for a place, and the places that are taken, by what's at each. -/
structure State where
  waiting : Nat
  /-- A piece of work that's to do the first of those that wait. -/
  laid : Nat
  /-- It's at a module. -/
  works : Nat
  /-- Its module has ended, or there was none left for it: it gives its place away next. -/
  leaves : Nat
  /-- How often the one who waits was told something (`State::told`). -/
  told : Nat := 0
  waits : End := .asks
  /-- How many modules were handed in since no place is taken any more. (For the theorems: the code doesn't count them.) -/
  late : Nat := 0

def State.places (s : State) : Nat := s.laid + s.works + s.leaves

/-- What the end goes by: each place is given back. -/
def Over (s : State) : Prop := s.places = 0

/-- What the end rests on; it can be left out (`bug_what_is_told_is_not_counted`). -/
structure Rules where
  /-- What the one who waits is told is counted, for he may be just before he sleeps. -/
  counts : Bool := true

/-- One of them tells whoever waits, who looks again. -/
def State.tells (s : State) (r : Rules) : State :=
  { s with told := if r.counts then s.told + 1 else s.told, waits := if s.waits = .sleeps then .asks else s.waits }

/-- One step of a piece's once the end has begun: a thread of the desks does it, or whoever waits. -/
inductive Own (r : Rules) : State → State → Prop where
  | takes {s} (l : 0 < s.laid) (q : 0 < s.waiting) :
      Own r s { s with laid := s.laid - 1, works := s.works + 1, waiting := s.waiting - 1 }
  | findsNone {s} (l : 0 < s.laid) (q : s.waiting = 0) : Own r s { s with laid := s.laid - 1, leaves := s.leaves + 1 }
  /-- Its module is done, and `kept` that waited for that are handed in. -/
  | ends {s} (w : 0 < s.works) (kept : Nat) :
      Own r s { s with works := s.works - 1, leaves := s.leaves + 1, waiting := s.waiting + kept }
  /-- Its place goes to the next module that waits, in a piece of its own, which whoever waits may do. -/
  | goesOn {s} (f : 0 < s.leaves) (q : 0 < s.waiting) : Own r s ({ s with leaves := s.leaves - 1, laid := s.laid + 1 }.tells r)
  | gives {s} (f : 0 < s.leaves) (q : s.waiting = 0) : Own r s ({ s with leaves := s.leaves - 1 }.tells r)

/-- What happens: one of the pieces goes on, or the one that waits, or somebody hands in a module. (No place is taken for that any more.) -/
inductive Step (r : Rules) : State → State → Prop where
  | own {s s'} (t : Own r s s') : Step r s s'
  | isOver {s} (a : s.waits = .asks) (o : Over s) : Step r s { s with waits := .isOver }
  | looks {s} (a : s.waits = .asks) (o : ¬ Over s) : Step r s { s with waits := .looks s.told }
  | asksAgain {s} (n : Nat) (a : s.waits = .looks n) (h : s.told ≠ n) : Step r s { s with waits := .asks }
  | sleeps {s} (a : s.waits = .looks s.told) : Step r s { s with waits := .sleeps }
  | handsIn {s} : Step r s { s with waiting := s.waiting + 1, late := if s.places = 0 then s.late + 1 else s.late }

/-- From where the end begins: with a module that waits there's a place taken (`enqueue`). -/
inductive Reachable (r : Rules) (s₀ : State) : State → Prop where
  | start (h : s₀.waits = .asks) (its : 0 < s₀.waiting → 0 < s₀.places) (late : s₀.late = 0) : Reachable r s₀ s₀
  | step {s s'} (h : Reachable r s₀ s) (t : Step r s s') : Reachable r s₀ s'

/-- **Theorem.** Once it's over none is at a module, and no piece is left that could do one, whatever is handed in. -/
theorem no_module_starts {r : Rules} {s : State} (over : Over s) : s.works = 0 ∧ ¬ ∃ s', Own r s s' := by
  simp only [Over, State.places] at over
  refine ⟨by omega, ?_⟩
  rintro ⟨_, t⟩
  cases t <;> omega

/-- **Theorem.** Until then one of the pieces has something to do. -/
theorem a_piece_goes_on {r : Rules} {s : State} (more : ¬ Over s) : ∃ s', Own r s s' := by
  simp only [Over, State.places] at more
  by_cases w : 0 < s.works
  · exact ⟨_, .ends w 0⟩
  · by_cases l : 0 < s.laid
    · by_cases q : 0 < s.waiting
      · exact ⟨_, .takes l q⟩
      · exact ⟨_, .findsNone l (by omega)⟩
    · by_cases q : 0 < s.waiting
      · exact ⟨_, .goesOn (by omega) q⟩
      · exact ⟨_, .gives (by omega) (by omega)⟩

/-- **Theorem.** What waits still when it's over was handed in after the last place had been given back; everything else has run. -/
theorem what_is_left_came_too_late {r : Rules} {s₀ s : State} (h : Reachable r s₀ s) (over : Over s) : s.waiting = s.late := by
  have its : (0 < s.places → s.late = 0) ∧ (s.places = 0 → s.waiting = s.late) := by
    clear over
    induction h with
    | start _ its late => exact ⟨fun _ => late, fun p => by omega⟩
    | step _ t ih =>
      cases t with
      | own t => cases t <;> simp only [State.places, State.tells] at ih ⊢ <;> grind
      | _ => simp only [State.places] at ih ⊢ <;> grind
  exact its.2 over

/-- Whoever waits has been told of each place given back since it asked, or is told. -/
theorem told {s₀ s : State} (h : Reachable {} s₀ s) :
    (s.waits = .sleeps → ¬ Over s) ∧ (∀ n, s.waits = .looks n → n ≤ s.told ∧ (n = s.told → ¬ Over s)) := by
  induction h with
  | start h _ _ => simp [h]
  | step _ t ih =>
    cases t with
    | own t => cases t <;> simp only [Over, State.places, State.tells] at ih ⊢ <;> grind
    | looks a o => simp only [Over, State.places] at ih o ⊢; grind
    | _ => simp only [Over, State.places] at ih ⊢ <;> grind

/-- **Theorem.** Whoever waits for the end doesn't sleep once it's there. -/
theorem nobody_sleeps_beside_the_end {s₀ s : State} (h : Reachable {} s₀ s) (sleeps : s.waits = .sleeps) : ¬ Over s := (told h).1 sleeps

/-- **Control.** That no module waits isn't enough: one still runs. -/
theorem bug_an_empty_queue_alone : ∃ s₀ s, Reachable {} s₀ s ∧ s₀.works = 0 ∧ s.waiting = 0 ∧ s.works = 1 :=
  ⟨⟨1, 1, 0, 0, 0, .asks, 0⟩, _, .step (.start rfl (by decide) rfl) (.own (.takes (by decide) (by decide))), rfl, rfl, rfl⟩

/-- **Control.** Nor that none is at work: one that waits has a place, and starts. -/
theorem bug_nobody_at_work_alone : ∃ s₀ s, Reachable {} s₀ s ∧ s₀.works = 0 ∧ s₀.leaves = 1 ∧ s.works = 1 :=
  ⟨⟨1, 0, 0, 1, 0, .asks, 0⟩, _,
    .step (.step (.start rfl (by decide) rfl) (.own (.goesOn (by decide) (by decide)))) (.own (.takes (by decide) (by decide))), rfl, rfl, rfl⟩

/-- **Control.** Where what's told isn't counted, the last place is given back between the question and the sleep, and it's over for good with one asleep
who waits for it. -/
theorem bug_what_is_told_is_not_counted : ∃ s₀ s, Reachable { counts := false } s₀ s ∧ Over s ∧ s.waits = .sleeps ∧
    ¬ ∃ s', Own { counts := false } s s' := by
  have h := Reachable.start (r := { counts := false }) (s₀ := ⟨0, 0, 0, 1, 0, .asks, 0⟩) rfl (by decide) rfl
  have h := h.step (.looks rfl (by simp [Over, State.places]))
  have h := h.step (.own (.gives (by decide) rfl))
  have h := h.step (.sleeps rfl)
  have over : Over (State.mk 0 0 0 0 0 .sleeps 0) := rfl
  exact ⟨_, _, h, over, rfl, (no_module_starts over).2⟩

end Lake

#print axioms Workers.each_has_a_thread
#print axioms Workers.nobody_works
#print axioms Workers.what_is_left_came_too_late
#print axioms Workers.nothing_is_left
#print axioms Workers.a_worker_goes_on
#print axioms Workers.bug_whoever_leaves_waits_for_the_queue
#print axioms Workers.each_step_brings_it_nearer
#print axioms Workers.bug_nobody_looks_at_the_end
#print axioms Lake.no_module_starts
#print axioms Lake.a_piece_goes_on
#print axioms Lake.what_is_left_came_too_late
#print axioms Lake.nobody_sleeps_beside_the_end
#print axioms Lake.bug_an_empty_queue_alone
#print axioms Lake.bug_nobody_at_work_alone
#print axioms Lake.bug_what_is_told_is_not_counted

end EndWithoutFreeing

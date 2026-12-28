/-!
# What the end of a process waits for (spec 044 FR53)

A process of slean's whose program has returned waits until its tasks have run, and Lake until its modules have, but not until a
thread has freed what it holds. So nobody joins the threads any more: under a lock it's noted of each that it has left its work for
good (the task manager's workers), and of each place that Lake has for a module what's at it, and the end goes by those counts. This file proves for any number of threads and tasks, and any order of their steps, from the moment on that
the end has begun, what has run when that's over, and that it comes to an end if the tasks do.

**The task manager's threads** (`Workers`). Once the end has begun Lean's runtime makes no worker any more, and each of its workers
that finds nothing queued leaves for good (spec 010 FR110). slean's threads aren't those workers, and may be more: one that sleeps is
let go though tasks are queued, for these are for the workers of Lean's whose task ends. So
* each task that has begun in Lean's runtime has a thread that comes for it, so it waits for no other task's end (`each_has_a_thread`): a
  program hung where that wasn't so, whose tasks wait for each other;
* once all threads are past their work none runs a task or will take one, and each task that has begun in Lean's runtime has run
  (`nobody_works`);
* what's queued then was queued after the last of Lean's workers had left, so there's none for it in Lean's runtime either
  (`what_is_left_came_too_late`);
* until then one of the threads has something to do (`a_worker_goes_on`).

**Lake's modules** (`Lake`) are pieces of work (spec 010 FR116), as many as it has places for them: each does the first module that waits, frees what
modules left, and gives its place to the next one that waits. Once each place is given back, or at the process's end none is at a module and none waits,
no module starts (`no_module_starts`); until then one of the pieces has something to do, for a thread of slean's or for whoever waits
(`a_piece_goes_on`). What waits still when it's over was handed in after the last place had been given back, by code that goes on beside
(`what_is_left_came_too_late`). And whoever waits for the end doesn't sleep beside it (`nobody_sleeps_beside_the_end`), though they let go of the lock
between the question and the sleep, to do what nobody comes for: they sleep only if nothing was said to be over since, and what's counted for that is
each time that somebody says so. Counted by the ended modules alone, the last place could be given back there, and they'd have slept for good
(`bug_modules_alone_are_counted`).

A step is what a thread does with the lock held; for one of the task manager's that has asked or sleeps, whoever has the lock does it
(spec 010 FR107). The tasks here are of one session: when a process ends that has run modules, theirs have ended, or nobody waits for
what's left of them (`shutdown`, `left_over`). Those with a thread of their own aren't here: the end waits for them after this, by
their number. One of Lake's pieces whose module the system refused a thread (spec 031 FR144) is at work until that module has run
again: it waits for a slot meanwhile, which another one's end gives it.

What the hold of the lock in which the end begins leaves is taken as given (`Workers.Start`): that each settled task has a thread
there, since `shutdown` starts those that are missing (if the system refuses one, a task has to wait for a thread whose own has
ended), and that all of Lean's workers have a task if any is still queued, since `entry_ends` has settled one for each that had none.

| here | in the code | as read |
|---|---|---|
| `Workers.takes`, `leaves`: what a thread that asks is told | `engines/slean-rt-core/src/task.rs` `TaskManager::settle` | `263ea014` |
| `Workers.takes`, `leaves`: one that sleeps gets a settled task or is let go | `engines/slean-rt-core/src/task.rs` `TaskManager::gives_out` | `c5d2cf08` |
| `Workers.ends`: the worker of Lean's whose task has ended takes a queued one | `engines/slean-rt-core/src/task.rs` `TaskManager::settles_next` | `9043f210` |
| `Workers.ends`: for whom queued tasks are | `engines/slean-rt-core/src/task.rs` `State::first_at_the_end` | `95b0e0fe` |
| `Workers.State.leans`: whoever has no task has left | `engines/slean-rt-core/src/task.rs` `State::idle_ones_leave` | `6c5f3f40` |
| `Workers.Start.busy` | `engines/slean-rt-core/src/task.rs` `TaskManager::entry_ends` | `9c749459` |
| `past` | `engines/slean-rt-core/src/task.rs` `TaskManager::lets_go` | `78d15c5b` |
| a thread asks until it's told to end, and takes nothing after that | `engines/slean-rt-core/src/task.rs` `TaskManager::worker_main` | `7c05355e` |
| no thread starts once the end has begun, | `engines/slean-rt-core/src/task.rs` `TaskManager::spawn_worker` | `60759cbf` |
| but in the hold of the lock in which it does: these are among the threads here | `engines/slean-rt-core/src/task.rs` `TaskManager::starts_worker` | `9e2299db` |
| `Workers.Start.threads`; the end goes by `past` | `engines/slean-rt-core/src/task.rs` `TaskManager::shutdown` | `c103253e` |
| `Lake.hands_in`: a module takes a place with it, if one is free and the end hasn't begun | `ports/slean-lake/src/build/lake_workers.rs` `enqueue` | `2529f90b` |
| `Lake.takes`: the first that waits is taken off the list and counted in one hold of the lock | `ports/slean-lake/src/build/lake_workers.rs` `at_one` | `7e2439dd` |
| `Lake.ends`: a module has ended, and that's told | `ports/slean-lake/src/build/lake_workers.rs` `AtWork::drop` | `50493e9f` |
| `Lake.leaves`: the place goes to the next one, or is given back where none waits, and that's told | `ports/slean-lake/src/build/lake_workers.rs` `OnesPlace::drop` | `478c6981` |
| the next one's piece lies in the queue, and that's told | `ports/slean-lake/src/build/lake_workers.rs` `begins_one` | `aae39c3f` |
| what's told is counted | `ports/slean-lake/src/build/lake_workers.rs` `State::tells` | `8b7fdf0f` |
| `Lake.Over`: the end goes by it, and sleeps only if nothing was told since it looked | `ports/slean-lake/src/build/lake_workers.rs` `wait_for_all` | `fa40f7ad` |
-/

namespace EndWithoutFreeing

namespace Workers

/-- The threads, by what they do, and the tasks. -/
structure State where
  /-- Queued, and no worker of Lean's has taken it. -/
  queued : Nat
  /-- It has begun in Lean's runtime, and no thread has it yet (`State::decided`). -/
  settled : Nat
  /-- The threads that ask next, sleep, start, or free something before they ask. -/
  looks : Nat
  /-- Those that run a task. -/
  works : Nat
  /-- Those that have left for good, and free what they hold. -/
  past : Nat
  /-- How many tasks were queued since none of Lean's workers is there any more. (For the theorems: the code doesn't count them.) -/
  late : Nat

/-- How many of Lean's workers are still there: each has a task, for whoever had none has left. -/
def State.leans (s : State) : Nat := s.works + s.settled
def State.threads (s : State) : Nat := s.looks + s.works + s.past

/-- What the hold of the lock leaves in which the end begins. -/
structure Start (s : State) : Prop where
  threads : s.settled ≤ s.looks
  busy : 0 < s.queued → 0 < s.leans
  late : s.late = 0

/-- What one of these threads does once the end has begun, or whoever has the lock for it. -/
inductive Own : State → State → Prop where
  | takes {s} (l : 0 < s.looks) (q : 0 < s.settled) :
      Own s { s with looks := s.looks - 1, works := s.works + 1, settled := s.settled - 1 }
  -- its task has ended: `kept` that waited for that are queued, `dead` of the queued ones are dropped, and Lean's worker takes the next one
  | ends {s} (w : 0 < s.works) (kept dead : Nat) :
      Own s { s with works := s.works - 1, looks := s.looks + 1
                     settled := s.settled + min 1 (s.queued + kept - dead), queued := s.queued + kept - dead - 1 }
  -- nothing is settled: it leaves, whatever is queued
  | leaves {s} (l : 0 < s.looks) (q : s.settled = 0) : Own s { s with looks := s.looks - 1, past := s.past + 1 }

/-- What happens: one of them does something, or somebody queues a task: one that runs, one with a thread of its own, or the event loop. -/
inductive Step : State → State → Prop where
  | own {s s'} (t : Own s s') : Step s s'
  | queue {s} : Step s { s with queued := s.queued + 1, late := if s.leans = 0 then s.late + 1 else s.late }

inductive Reachable (s₀ : State) : State → Prop where
  | start : Reachable s₀ s₀
  | step {s s'} (h : Reachable s₀ s) (t : Step s s') : Reachable s₀ s'

structure Inv (s₀ s : State) : Prop where
  threads : s.threads = s₀.threads
  /-- Each settled task has a thread that comes for it. -/
  served : s.settled ≤ s.looks
  none_late : 0 < s.leans → s.late = 0
  all_late : s.leans = 0 → s.queued = s.late

theorem inv {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) : Inv s₀ s := by
  induction h with
  | start =>
    refine ⟨rfl, b.threads, fun _ => b.late, fun z => ?_⟩
    have := b.busy; have := b.late; omega
  | @step s s' _ t ih =>
    obtain ⟨threads, served, none_late, all_late⟩ := ih
    cases t with
    | queue =>
      refine ⟨threads, served, fun p => ?_, fun z => ?_⟩
      · show (if s.leans = 0 then s.late + 1 else s.late) = 0
        have p : 0 < s.leans := p
        rw [ite_eq_right (Nat.ne_of_gt p)]; exact none_late p
      · show s.queued + 1 = if s.leans = 0 then s.late + 1 else s.late
        have z : s.leans = 0 := z
        rw [ite_eq_left z, all_late z]
    | own t =>
      cases t <;> constructor <;> simp only [State.threads, State.leans] at * <;> omega

/-- **Theorem.** Each task that has begun in Lean's runtime, and that no thread has yet, has one that comes for it, whatever those that run do:
one of them may wait for it. -/
theorem each_has_a_thread {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) : s.settled ≤ s.looks := (inv b h).served

/-- **Theorem.** Once as many threads are past their work as there are, none runs a task or is about to take one, and none that has begun
in Lean's runtime is left. -/
theorem nobody_works {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) (all : s.past = s₀.threads) :
    s.works = 0 ∧ s.looks = 0 ∧ s.settled = 0 := by
  have i := inv b h
  have t := i.threads; have v := i.served
  simp only [State.threads] at t all
  omega

/-- **Theorem.** What's still queued then was queued after the last of Lean's workers had left. -/
theorem what_is_left_came_too_late {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) (all : s.past = s₀.threads) : s.queued = s.late := by
  have w := nobody_works b h all
  exact (inv b h).all_late (by simp only [State.leans]; omega)

/-- **Theorem.** When the last of Lean's workers leaves, nothing is queued: whatever was before has begun, and by `nobody_works` has run. -/
theorem nothing_is_left {s s' : State} (t : Step s s') (before : 0 < s.leans) (now : s'.leans = 0) : s'.queued = 0 := by
  cases t with
  | queue => simp only [State.leans] at *; omega
  | own t => cases t <;> simp only [State.leans] at * <;> omega

/-- **Theorem.** As long as one isn't past its work, one has something to do. -/
theorem a_worker_goes_on {s₀ s : State} (b : Start s₀) (h : Reachable s₀ s) (some : s.past ≠ s₀.threads) : ∃ s', Own s s' := by
  have t := (inv b h).threads
  simp only [State.threads] at t some
  by_cases w : 0 < s.works
  · exact ⟨_, .ends w 0 0⟩
  · by_cases q : 0 < s.settled
    · have := (inv b h).served
      exact ⟨_, .takes (by omega) q⟩
    · exact ⟨_, .leaves (by omega) (by omega)⟩

/-- **Control.** If a thread left only when nothing is queued, the process would never end where a task comes too late: Lean's workers have
left, and nobody takes it. (`late_queues`: `main` returns, and then a task with a thread of its own queues one. With stock Lean the process ends.) -/
theorem bug_whoever_leaves_waits_for_the_queue :
    ∃ s₀ s, Start s₀ ∧ Reachable s₀ s ∧ s.past ≠ s₀.threads ∧ 0 < s.queued ∧ ∀ s', Own s s' → s'.past = s.past + 1 := by
  refine ⟨⟨0, 0, 1, 0, 0, 0⟩, _, ⟨by decide, by decide, rfl⟩, .step .start .queue, by decide, by decide, fun s' t => ?_⟩
  cases t with
  | takes _ q => exact absurd q (by decide)
  | ends w => exact absurd w (by decide)
  | leaves => rfl

/-- **Control.** If a settled task had no thread where the end begins, all that can happen is that one which runs ends; and if that one waits for
it, nothing does. (`shutdown` starts the threads that are missing.) -/
theorem bug_a_settled_task_has_no_thread : ∃ s₀ : State, ¬ Start s₀ ∧ 0 < s₀.settled ∧ ∀ s', Own s₀ s' → s'.works < s₀.works := by
  refine ⟨⟨0, 1, 0, 1, 0, 0⟩, fun b => absurd b.threads (by decide), by decide, fun s' t => ?_⟩
  cases t with
  | takes l => exact absurd l (by decide)
  | ends => exact Nat.one_pos
  | leaves l => exact absurd l (by decide)

/-- A thread that sleeps leaves while a task is queued, and that one runs all the same: the worker whose task ends takes it. -/
theorem one_leaves_though_something_is_queued :
    ∃ s₀ s, Start s₀ ∧ Reachable s₀ s ∧ s₀.queued = 1 ∧ s.past = s₀.threads ∧ s.queued = 0 := by
  have h : Reachable ⟨1, 0, 1, 1, 0, 0⟩ _ := .start
  have h := h.step (.own (.leaves (by decide) rfl))
  have h := h.step (.own (.ends (by decide) 0 0))
  have h := h.step (.own (.takes (by decide) (by decide)))
  have h := h.step (.own (.ends (by decide) 0 0))
  have h := h.step (.own (.leaves (by decide) rfl))
  exact ⟨_, _, ⟨by decide, by decide, rfl⟩, h, rfl, rfl, rfl⟩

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
  /-- Its module has ended, or there was none left for it: it frees what one left, and then gives its place away. -/
  frees : Nat
  /-- How often one of them has said that something is over (`State::ended`). -/
  said : Nat := 0
  waits : End := .asks
  /-- How many modules were handed in since no place is taken any more. (For the theorems: the code doesn't count them.) -/
  late : Nat := 0

def State.places (s : State) : Nat := s.laid + s.works + s.frees

/-- What the end goes by: each place is given back. Where the process ends with it (`isDone`, spec 044 FR53), one that only frees isn't waited for. -/
def Over (isDone : Bool) (s : State) : Prop := s.places = 0 ∨ isDone = true ∧ s.works = 0 ∧ s.waiting = 0

/-- What the end rests on; it can be left out (`bug_modules_alone_are_counted`). -/
structure Rules where
  /-- What's counted is each time that somebody tells the one who waits, not the ended modules alone. -/
  countsPlaces : Bool := true

/-- One of them says that something is over: whoever waits for that looks again. -/
def State.says (s : State) (isCounted : Bool) : State :=
  { s with said := if isCounted then s.said + 1 else s.said, waits := if s.waits = .sleeps then .asks else s.waits }

/-- One step of a piece's once the end has begun: a thread of the desks does it, or whoever waits. -/
inductive Own (r : Rules) : State → State → Prop where
  | takes {s} (l : 0 < s.laid) (q : 0 < s.waiting) :
      Own r s { s with laid := s.laid - 1, works := s.works + 1, waiting := s.waiting - 1 }
  | findsNone {s} (l : 0 < s.laid) (q : s.waiting = 0) : Own r s { s with laid := s.laid - 1, frees := s.frees + 1 }
  /-- Its module is done, and `kept` that waited for that are handed in. -/
  | ends {s} (w : 0 < s.works) (kept : Nat) :
      Own r s ({ s with works := s.works - 1, frees := s.frees + 1, waiting := s.waiting + kept }.says true)
  /-- Its place goes to the next module that waits, in a piece of its own. -/
  | goesOn {s} (f : 0 < s.frees) (q : 0 < s.waiting) :
      Own r s ({ s with frees := s.frees - 1, laid := s.laid + 1 }.says r.countsPlaces)
  | gives {s} (f : 0 < s.frees) (q : s.waiting = 0) : Own r s ({ s with frees := s.frees - 1 }.says r.countsPlaces)

/-- What happens: one of the pieces goes on, or the one that waits, or somebody hands in a module. (No place is taken for that any more.) -/
inductive Step (r : Rules) (isDone : Bool) : State → State → Prop where
  | own {s s'} (t : Own r s s') : Step r isDone s s'
  | isOver {s} (a : s.waits = .asks) (o : Over isDone s) : Step r isDone s { s with waits := .isOver }
  | looks {s} (a : s.waits = .asks) (o : ¬ Over isDone s) : Step r isDone s { s with waits := .looks s.said }
  | asksAgain {s} (n : Nat) (a : s.waits = .looks n) (h : s.said ≠ n) : Step r isDone s { s with waits := .asks }
  | sleeps {s} (a : s.waits = .looks s.said) : Step r isDone s { s with waits := .sleeps }
  | handsIn {s} : Step r isDone s { s with waiting := s.waiting + 1, late := if s.places = 0 then s.late + 1 else s.late }

/-- From where the end begins: with a module that waits there's a place taken (`enqueue`). -/
inductive Reachable (r : Rules) (isDone : Bool) (s₀ : State) : State → Prop where
  | start (h : s₀.waits = .asks) (its : 0 < s₀.waiting → 0 < s₀.places) (late : s₀.late = 0) : Reachable r isDone s₀ s₀
  | step {s s'} (h : Reachable r isDone s₀ s) (t : Step r isDone s s') : Reachable r isDone s₀ s'

/-- **Theorem.** Once it's over no module starts, whatever the pieces do, unless somebody hands one in. -/
theorem no_module_starts {r : Rules} {isDone : Bool} {s s' : State} (over : Over isDone s) (t : Own r s s') : Over isDone s' ∧ s'.works = 0 := by
  cases t <;> simp only [Over, State.places, State.says] at over ⊢ <;> grind

/-- **Theorem.** Until then one of the pieces has something to do. -/
theorem a_piece_goes_on {r : Rules} {isDone : Bool} {s : State} (more : ¬ Over isDone s) : ∃ s', Own r s s' := by
  simp only [Over, State.places, not_or] at more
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
theorem what_is_left_came_too_late {r : Rules} {isDone : Bool} {s₀ s : State} (h : Reachable r isDone s₀ s) (over : Over isDone s) :
    s.works = 0 ∧ s.waiting = s.late := by
  have its : (0 < s.places → s.late = 0) ∧ (s.places = 0 → s.waiting = s.late) := by
    clear over
    induction h with
    | start _ its late => exact ⟨fun _ => late, fun p => by omega⟩
    | step _ t ih =>
      cases t with
      | own t => cases t <;> simp only [State.places, State.says] at ih ⊢ <;> grind
      | _ => simp only [State.places] at ih ⊢ <;> grind
  simp only [Over, State.places] at over its
  grind

/-- Whoever waits has been told of each end since it asked, or is told. -/
theorem told {isDone : Bool} {s₀ s : State} (h : Reachable {} isDone s₀ s) :
    (s.waits = .sleeps → ¬ Over isDone s) ∧ (∀ n, s.waits = .looks n → n ≤ s.said ∧ (n = s.said → ¬ Over isDone s)) := by
  induction h with
  | start h _ _ => simp [h]
  | step _ t ih =>
    cases t with
    | own t => cases t <;> simp only [Over, State.places, State.says] at ih ⊢ <;> grind
    | looks a o => simp only [Over, State.places] at ih o ⊢; grind
    | _ => simp only [Over, State.places] at ih ⊢ <;> grind

/-- **Theorem.** Whoever waits for the end doesn't sleep once it's there. -/
theorem nobody_sleeps_beside_the_end {isDone : Bool} {s₀ s : State} (h : Reachable {} isDone s₀ s) (sleeps : s.waits = .sleeps) :
    ¬ Over isDone s := (told h).1 sleeps

/-- **Control.** That no module waits isn't enough: one still runs. -/
theorem bug_an_empty_queue_alone : ∃ s₀ s, Reachable {} true s₀ s ∧ s₀.works = 0 ∧ s.waiting = 0 ∧ s.works = 1 :=
  ⟨⟨1, 1, 0, 0, 0, .asks, 0⟩, _, .step (.start rfl (by decide) rfl) (.own (.takes (by decide) (by decide))), rfl, rfl, rfl⟩

/-- **Control.** Nor that none is at work: one that waits has a place, and starts. -/
theorem bug_nobody_at_work_alone : ∃ s₀ s, Reachable {} true s₀ s ∧ s₀.works = 0 ∧ s₀.frees = 1 ∧ s.works = 1 :=
  ⟨⟨1, 0, 0, 1, 0, .asks, 0⟩, _,
    .step (.step (.start rfl (by decide) rfl) (.own (.goesOn (by decide) (by decide)))) (.own (.takes (by decide) (by decide))), rfl, rfl, rfl⟩

/-- **Control.** Where the ended modules alone are counted, the last place is given back between the question and the sleep, and it's over for good
with one asleep who waits for it. -/
theorem bug_modules_alone_are_counted : ∃ s₀ s, Reachable { countsPlaces := false } false s₀ s ∧ Over false s ∧ s.waits = .sleeps ∧
    ¬ ∃ s', Own { countsPlaces := false } s s' := by
  have h := Reachable.start (r := { countsPlaces := false }) (isDone := false) (s₀ := ⟨0, 0, 0, 1, 0, .asks, 0⟩) rfl (by decide) rfl
  have h := h.step (.looks rfl (by simp [Over, State.places]))
  have h := h.step (.own (.gives (by decide) rfl))
  have h := h.step (.sleeps rfl)
  refine ⟨_, _, h, .inl rfl, rfl, ?_⟩
  rintro ⟨_, t⟩
  cases t <;> contradiction

end Lake

#print axioms Workers.each_has_a_thread
#print axioms Workers.nobody_works
#print axioms Workers.what_is_left_came_too_late
#print axioms Workers.nothing_is_left
#print axioms Workers.a_worker_goes_on
#print axioms Workers.bug_whoever_leaves_waits_for_the_queue
#print axioms Workers.bug_a_settled_task_has_no_thread
#print axioms Workers.one_leaves_though_something_is_queued
#print axioms Lake.no_module_starts
#print axioms Lake.a_piece_goes_on
#print axioms Lake.what_is_left_came_too_late
#print axioms Lake.nobody_sleeps_beside_the_end
#print axioms Lake.bug_an_empty_queue_alone
#print axioms Lake.bug_nobody_at_work_alone
#print axioms Lake.bug_modules_alone_are_counted

end EndWithoutFreeing

/-!
# No task that can run is left lying (`engines/slean-rt-core/src/task.rs`, spec 010 FR96, FR100, FR107)

**What this doesn't prove, so that nobody takes it for more:**

* **The shutdown isn't in it**: what becomes of tasks that are queued or made once `main` has ended.
* **The bound of `each_gets_its_turn` goes up by a few steps each time that workers give their memory back**: once for each
  `collect_all`, once for each time that a worker was idle for long, and once for each worker that a run's end wakes (`Kind.sweep`).
  Nothing else puts a settled task off.

A thread that ends a task, starts one or begins to wait doesn't stand at the task manager's lock for that: it writes down what's to
be done, in the line (`TaskManager::line`), and whoever has the lock does it. And a worker sleeps, or rests, though something is
there to run, where others come for it. So two things could go wrong: an entry stands in the line and nobody looks there any more,
or a task can run and no worker comes. This file has these rules as the code has them, for any number of threads, workers and tasks
and any order of their steps, and proves that neither happens:

* While anything stands in the line, a thread has the manager's lock and looks there before it does anything else, or gets it next,
  or tries to (`TaskLine.somebody_is_at_the_line`); when none does, all is done (`TaskLine.nothing_is_left_in_the_line`).
* For a task that has been settled to run next (`State::decided`, the row) a worker comes, or one looks after the row in
  `WAITS_FOR`, or the system has refused a thread, and a worker that runs a task takes it after that (`one_goes_on`). They take the
  first of the row after a number of steps of theirs that's known when it gets there (`toGo`), however many tasks the others queue
  meanwhile and whether those that run end or not (`each_gets_its_turn`); so each task in it gets a worker, one after the other.
* While a queued task may run, a worker has asked or is on its way, or it's the clock alone that has allowed it (FR77): then one
  that sleeps looks by the clock (`one_comes_for_the_queue`).

## The line

What a thread writes into the line and the value of the task that ended are one step, since the line's lock is held for both. The
counters `TaskManager::more` and the line itself are one here, since they're changed with that lock held.

A thread that hands something in reads `they_wait` after that; one that won't look again sets it, and looks at the line after that.
Both have a full fence in between, so one of the two sees what the other did. In the model each of these four is a step of its own,
and the steps of all threads come in some order: that's what the two fences are for. All other fields are read and written with the
manager's lock held.

## The workers

While a thread has the manager's lock (`State.held`), it does one step here for each thing that was handed in or that it came for
(`does`, `settle`), one for the tasks that begin once such a thing is done (`entry_ends`, FR110: `Step.begins`), and one for the
end of its hold (`gives_out`: `Step.ends` here). Nobody else has the lock in between, but workers may ask meanwhile, and the clock
goes on. What's said of the workers holds whenever nobody has the lock. A worker that asks counts itself first, before anybody can
see that its task has ended, and is off the count when it's answered; the answer to one that finds the lock free is the same
without the count in between (`asks`, `takes` and `answers`, one after the other).

What isn't said of a state, any step may choose: how many of the queued tasks may run (`State::next`, which goes by seats, modules
and turns, FR77, FR83), which of them are dead, whether the lock is crowded or busy, whether the system gives a thread, and when
the clock allows one more. So a theorem holds whatever `CROWDED`, `BUSY`, `MOSTLY`, `ENOUGH_ASK`, `SHORT` and `WAITS_FOR` say: they
choose between ways that are each right.

Two things are taken as given. A worker that has asked or has been woken gets a processor some time, and a worker that has a task
and asks after it does so once its task ends: the code between runs nothing of Lean's and frees no object. And a thread that the
system refuses though no worker has a task ends the process (`crate::stop::no_thread`, FR91).

Not here either: the tasks that have a thread of their own, and those that are left over of a session that ended.

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| TaskLine: `push`, `pushHas` | `engines/slean-rt-core/src/task.rs` `TaskManager::ends_with` | `b70f0add` |
| TaskLine: `push` | `engines/slean-rt-core/src/task.rs` `TaskManager::hands_in` | `919795c9` |
| TaskLine: `works`, for one that writes nothing down | `engines/slean-rt-core/src/task.rs` `TaskManager::ends_first` | `c584efe3` |
| TaskLine: `hasTo`, `needNot` | `engines/slean-rt-core/src/task.rs` `Lock::sees_to` | `532a2535` |
| TaskLine: `tries`, `taken` | `engines/slean-rt-core/src/task.rs` `Lock::tries` | `f3393641` |
| TaskLine: `tries`, `taken` | `engines/slean-rt-core/src/task.rs` `Lock::gets_it` | `f76869c6` |
| TaskLine: `comes`, `gets` | `engines/slean-rt-core/src/task.rs` `Lock::lock` | `0aaa4af2` |
| TaskLine: `gets`, `tries`: `wait` is taken back | `engines/slean-rt-core/src/task.rs` `Lock::looks_again` | `e1b20384` |
| TaskLine: `gets`, `tries` | `engines/slean-rt-core/src/task.rs` `Lock::begins` | `01cff650` |
| TaskLine: `tells` | `engines/slean-rt-core/src/task.rs` `Lock::others_wait` | `4e76d017` |
| TaskLine: `finds`, `gives`, `again`, `over`, `looksLast`, `givesLast` | `engines/slean-rt-core/src/task.rs` `Lock::unlock` | `31043644` |
| TaskLine: `looksLast`, `goesOn` | `engines/slean-rt-core/src/task.rs` `Lock::may_sleep` | `53358978` |
| TaskLine: `givesLast`, `gets` | `engines/slean-rt-core/src/task.rs` `Lock::wait` | `d5b3026d` |
| TaskLine: `finds`, `looksLast` | `engines/slean-rt-core/src/task.rs` `TaskManager::owes_nothing` | `8270ad90` |
| TaskLine: `works` | `engines/slean-rt-core/src/task.rs` `TaskManager::work_off` | `9127241d` |
| TaskLine: `works`, also as the process's end begins | `engines/slean-rt-core/src/task.rs` `TaskManager::empties_the_line` | `93201482` |
| `queues`, `changes`, `answers`, `news`, `here` | `engines/slean-rt-core/src/task.rs` `TaskManager::does` | `666484be` |
| `queues` | `engines/slean-rt-core/src/task.rs` `TaskManager::starts` | `e5217205` |
| `changes`: a task waits | `engines/slean-rt-core/src/task.rs` `TaskManager::begins_to_wait` | `3de01634` |
| `asks`, then `answers`; `Asks` | `engines/slean-rt-core/src/task.rs` `TaskManager::step` | `b534b87d` |
| `Asks` | `engines/slean-rt-core/src/task.rs` `Own::asks` | `8b4dcdd2` |
| `next`, `begins` | `engines/slean-rt-core/src/task.rs` `TaskManager::settles_next` | `9043f210` |
| `answer` | `engines/slean-rt-core/src/task.rs` `TaskManager::settle` | `263ea014` |
| `givesOut`, `handsOut` | `engines/slean-rt-core/src/task.rs` `TaskManager::gives_out` | `c5d2cf08` |
| `settles`, `begins` | `engines/slean-rt-core/src/task.rs` `TaskManager::settles_all` | `2a14f8c4` |
| `begins` | `engines/slean-rt-core/src/task.rs` `TaskManager::entry_ends` | `9c749459` |
| `queues`, `changes`: how many of them may run | `engines/slean-rt-core/src/task.rs` `State::queue` | `9239f532` |
| `queues`, `changes`: how many of them may run | `engines/slean-rt-core/src/task.rs` `State::count` | `7331b38f` |
| `settles`: one that looks by the clock | `engines/slean-rt-core/src/task.rs` `TaskManager::looks_again` | `1ebba64c` |
| `handsOut`: one that looks after the row | `engines/slean-rt-core/src/task.rs` `TaskManager::looks_after_the_row` | `fa14011b` |
| `give` | `engines/slean-rt-core/src/task.rs` `TaskManager::gives_to` | `a37a7ede` |
| `give`, `runs`: `given` | `engines/slean-rt-core/src/task.rs` `State::first_settled` | `5e6267e7` |
| `spawn` | `engines/slean-rt-core/src/task.rs` `TaskManager::spawn_worker` | `60759cbf` |
| `spawn` | `engines/slean-rt-core/src/task.rs` `TaskManager::starts_worker` | `9e2299db` |
| `looks`, `looksByTheClock` | `engines/slean-rt-core/src/task.rs` `TaskManager::looks` | `a1eae23a` |
| `sleepers`, `looker` | `engines/slean-rt-core/src/task.rs` `State::is_up` | `41ffe152` |
| `sleepers` | `engines/slean-rt-core/src/task.rs` `State::sleeps` | `0de0391c` |
| `idles`: one that a run's end wakes | `engines/slean-rt-core/src/task.rs` `tell_workers` | `e10e9d91` |
| `sweeps` | `engines/slean-rt-core/src/task.rs` `TaskManager::sleepers_sweep` | `bc7e0136` |
| `asksAgain`, `idles`, `here`, `news` | `engines/slean-rt-core/src/task.rs` `TaskManager::worker_main` | `7c05355e` |
| `answer`: how it reaches the worker | `engines/slean-rt-core/src/task.rs` `Own::tells` | `110411ff` |
| `answer`: how it reaches the worker | `engines/slean-rt-core/src/task.rs` `Own::told` | `aa619e62` |
| `sits`, and who goes on | `engines/slean-rt-core/src/task.rs` `Later::before_unlock` | `e6a49a8e` |
| `changes`: a task waits for something else, or goes on | `engines/slean-rt-core/src/task.rs` `lending` | `94bc1aaa` |
| `changes`: a session has ended | `engines/slean-rt-core/src/task.rs` `end_session` | `67615b14` |
| `lean` | `engines/slean-rt-core/src/task.rs` `keep_or_init_task_manager` | `a6bf62ad` |
| `sweeps` | `engines/slean-rt-core/src/task.rs` `collect_all` | `347dadcc` |
-/

namespace TaskLine

/-- Where a thread is. -/
inductive Pc where
  /-- It has nothing to do with the line: it computes, sleeps, or waits for something else. -/
  | out
  /-- It has handed something in, and asks next whether it has to wait (`sees_to`). -/
  | pushed
  /-- It needn't, and tries the lock next. -/
  | tries
  /-- It waits for the lock. -/
  | waits
  /-- It has the lock, and looks at the line before it gives it back. -/
  | has
  /-- It has the lock and has found the line empty. It looks again once it has given it back. -/
  | empty
  /-- It has given the lock back, and looks at the line once more. -/
  | looks
  /-- It has the lock, has told the others to wait (`they_wait`), and looks at the line for the last time next. -/
  | last
  /-- It has the lock and has looked there for the last time: it does what it has found, gives the lock back, and doesn't look any more. -/
  | lastLooked
deriving DecidableEq

structure State where
  /-- How many entries stand in the line. -/
  line : Nat := 0
  /-- `TaskManager::they_wait`. -/
  wait : Bool := false
  /-- Who has the manager's lock. -/
  owner : Option Nat := none
  pc : Nat → Pc := fun _ => .out

def goes (s : State) (i : Nat) (p : Pc) : Nat → Pc := fun j => if j = i then p else s.pc j

inductive Step : State → State → Prop where
  -- `ends_with`, `hands_in`: the entry and the value in one step
  | push {s} (i) (h : s.pc i = .out) : Step s { s with line := s.line + 1, pc := goes s i .pushed }
  -- `step`, `wait_for`: it had tried the lock before, and it was free, but something stood in the line
  | pushHas {s} (i) (h : s.pc i = .has) : Step s { s with line := s.line + 1 }
  -- `sees_to`: it waits if it's told to, or since many entries stand there
  | hasTo {s} (i) (h : s.pc i = .pushed) : Step s { s with pc := goes s i .waits }
  | needNot {s} (i) (h : s.pc i = .pushed) (w : s.wait = false) : Step s { s with pc := goes s i .tries }
  -- `tries`: the lock is free, or taken
  | tries {s} (i) (h : s.pc i = .tries) (f : s.owner = none) :
      Step s { s with owner := some i, wait := false, pc := goes s i .has }
  | taken {s} (i j) (h : s.pc i = .tries) (f : s.owner = some j) : Step s { s with pc := goes s i .out }
  -- `Lock::lock`, for whatever a thread wants there, and one that a condition variable wakes
  | comes {s} (i) (h : s.pc i = .out) : Step s { s with pc := goes s i .waits }
  | gets {s} (i) (h : s.pc i = .waits) (f : s.owner = none) :
      Step s { s with owner := some i, wait := false, pc := goes s i .has }
  -- `work_off`: it does what stands there
  | works {s} (i) (h : s.pc i = .has) : Step s { s with line := 0 }
  -- `unlock`: it finds nothing there (`owes_nothing`), gives the lock back, and looks once more
  | finds {s} (i) (h : s.pc i = .has) (e : s.line = 0) : Step s { s with pc := goes s i .empty }
  | gives {s} (i) (h : s.pc i = .empty) : Step s { s with owner := none, pc := goes s i .looks }
  | again {s} (i) (h : s.pc i = .looks) (o : 0 < s.line) : Step s { s with pc := goes s i .tries }
  | over {s} (i) (h : s.pc i = .looks) (o : s.line = 0) : Step s { s with pc := goes s i .out }
  -- `others_wait`: it won't look again but for once, since it has done so for long or is about to sleep (`may_sleep`), and says so first
  | tells {s} (i) (h : s.pc i = .has) : Step s { s with wait := true, pc := goes s i .last }
  -- it takes out what stands there by then; what's handed in after that is for who hands it in, however much that is
  | looksLast {s} (i) (h : s.pc i = .last) : Step s { s with line := 0, pc := goes s i .lastLooked }
  -- (`may_sleep`, where something stands there: it doesn't sleep, and is done with the lock as it would be otherwise)
  | goesOn {s} (i) (h : s.pc i = .last) : Step s { s with pc := goes s i .has }
  | givesLast {s} (i) (h : s.pc i = .lastLooked) : Step s { s with owner := none, pc := goes s i .out }

inductive Reachable : State → Prop where
  | init : Reachable {}
  | step {s s'} (h : Reachable s) (st : Step s s') : Reachable s'

/-- The thread has the lock. -/
def Pc.holds : Pc → Prop
  | .has | .empty | .last | .lastLooked => True
  | _ => False

/-- The thread looks at the line, or gets the lock and looks there then, before it does anything else. -/
def Pc.isAtIt : Pc → Prop
  | .out | .lastLooked => False
  | _ => True

structure Inv (s : State) : Prop where
  own : ∀ i, (s.pc i).holds ↔ s.owner = some i
  told : ∀ i, s.pc i = .last ∨ s.pc i = .lastLooked → s.wait = true
  /-- What was handed in after the last look is its thread's, which waits for the lock. -/
  late : ∀ i, s.pc i = .lastLooked → 0 < s.line → ∃ k, s.pc k = .pushed ∨ s.pc k = .waits
  seen : 0 < s.line → ∃ k, (s.pc k).isAtIt

theorem goes_self (s : State) (i : Nat) (p : Pc) : goes s i p i = p := by simp [goes]
theorem goes_other (s : State) {i j : Nat} (p : Pc) (h : j ≠ i) : goes s i p j = s.pc j := by simp [goes, h]

theorem inv {s : State} (h : Reachable s) : Inv s := by
  induction h with
  | init => exact ⟨by simp [Pc.holds], by simp, by simp, by simp⟩
  | @step s s' _ st ih =>
    obtain ⟨own, told, late, seen⟩ := ih
    -- the owner is one thread
    have one {i j : Nat} (a : (s.pc i).holds) (b : (s.pc j).holds) : i = j := by
      have := (own i).1 a; have := (own j).1 b; simp_all
    have other {i j : Nat} {p : Pc} (h : s.pc i = p) (n : s.pc j ≠ p) : j ≠ i := fun e => n (e ▸ h)
    cases st with
    | push i h =>
      refine ⟨fun j => ?_, fun j => ?_, fun j e _ => ⟨i, .inl (goes_self ..)⟩, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases e : j = i
        · subst e; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, e] using own j
      · by_cases e : j = i
        · subst e; simp [goes]
        · simpa [goes, e] using told j
    | hasTo i h =>
      refine ⟨fun j => ?_, fun j => ?_, fun j e l => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases e : j = i
        · subst e; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, e] using own j
      · by_cases e : j = i
        · subst e; simp [goes]
        · simpa [goes, e] using told j
      · exact ⟨i, .inr (goes_self ..)⟩
    | needNot i h w =>
      refine ⟨fun j => ?_, fun j => ?_, fun j e l => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases e : j = i
        · subst e; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, e] using own j
      · by_cases e : j = i
        · subst e; simp [goes]
        · simpa [goes, e] using told j
      · -- nobody has told him to wait, so nobody has looked for the last time
        have e' : s.pc j = .lastLooked := by
          by_cases x : j = i
          · subst x; simp [goes] at e
          · simpa [goes, x] using e
        have := told j (.inr e'); simp_all
    | tries i h f | gets i h f =>
      have none j : ¬ (s.pc j).holds := fun a => by have := (own j).1 a; simp_all
      refine ⟨fun j => ?_, fun j e => ?_, fun j e _ => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases e : j = i
        · subst e; simp [goes, Pc.holds]
        · have := none j; simp [goes, e, this]; exact fun x => e x.symm
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · simp only [goes, x, ite_false] at e
          exact absurd (by rcases e with e | e <;> simp [e, Pc.holds]) (none j)
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · simp only [goes, x, ite_false] at e
          exact absurd (by simp [e, Pc.holds]) (none j)
    | taken i o h f =>
      have ho : (s.pc o).holds := (own o).2 f
      have oi : o ≠ i := fun e => by subst e; simp [h, Pc.holds] at ho
      have stays {k : Nat} (n : s.pc k ≠ .tries) : goes s i .out k = s.pc k := goes_other s _ (other h n)
      refine ⟨fun j => ?_, fun j => ?_, fun j e l => ?_, fun l => ?_⟩
      · by_cases e : j = i
        · subst e; simp [goes, Pc.holds, f]; exact oi
        · simpa [goes, e] using own j
      · by_cases e : j = i
        · subst e; simp [goes]
        · simpa [goes, e] using told j
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · obtain ⟨k, hk⟩ := late j (by simpa [goes, x] using e) l
          exact ⟨k, by simp only; rw [stays (by rcases hk with hk | hk <;> simp [hk])]; exact hk⟩
      · -- whoever has the lock looks there, or has looked for the last time: then somebody waits for the lock
        by_cases x : s.pc o = .lastLooked
        · obtain ⟨k, hk⟩ := late o x l
          exact ⟨k, by simp only; rw [stays (by rcases hk with hk | hk <;> simp [hk])]; rcases hk with hk | hk <;> simp [hk, Pc.isAtIt]⟩
        · refine ⟨o, ?_⟩
          simp only; rw [goes_other s _ oi]
          cases p : s.pc o <;> simp_all [Pc.holds, Pc.isAtIt]
    | comes i h =>
      refine ⟨fun j => ?_, fun j => ?_, fun j e l => ⟨i, .inr (goes_self ..)⟩, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases e : j = i
        · subst e; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, e] using own j
      · by_cases e : j = i
        · subst e; simp [goes]
        · simpa [goes, e] using told j
    | works i h => exact ⟨own, told, by simp, by simp⟩
    | pushHas i h =>
      refine ⟨own, told, fun j e _ => ?_, fun _ => ⟨i, by simp [h, Pc.isAtIt]⟩⟩
      have e : s.pc j = .lastLooked := e
      have x : j = i := one (by simp [e, Pc.holds]) (by simp [h, Pc.holds])
      subst x; rw [h] at e; cases e
    | finds i h e =>
      refine ⟨fun j => ?_, fun j => ?_, fun j _ l => absurd l (by simp [e]), fun l => absurd l (by simp [e])⟩
      · by_cases x : j = i
        · subst x; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, x] using own j
      · by_cases x : j = i
        · subst x; simp [goes]
        · simpa [goes, x] using told j
    | gives i h =>
      have hi : (s.pc i).holds := by simp [h, Pc.holds]
      refine ⟨fun j => ?_, fun j => ?_, fun j e _ => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases x : j = i
        · subst x; simp [goes, Pc.holds]
        · simp only [goes, x, ite_false]
          exact ⟨fun a => absurd (one a hi) x, fun a => by simp at a⟩
      · by_cases x : j = i
        · subst x; simp [goes]
        · simpa [goes, x] using told j
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · exact absurd (one (by simp only [goes, x, ite_false] at e; simp [e, Pc.holds]) hi) x
    | again i h o =>
      have stays {k : Nat} (n : s.pc k ≠ .looks) : goes s i .tries k = s.pc k := goes_other s _ (other h n)
      refine ⟨fun j => ?_, fun j => ?_, fun j e l => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases e : j = i
        · subst e; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, e] using own j
      · by_cases e : j = i
        · subst e; simp [goes]
        · simpa [goes, e] using told j
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · obtain ⟨k, hk⟩ := late j (by simpa [goes, x] using e) l
          exact ⟨k, by simp only; rw [stays (by rcases hk with hk | hk <;> simp [hk])]; exact hk⟩
    | over i h o =>
      have e := o
      refine ⟨fun j => ?_, fun j => ?_, fun j _ l => absurd l (by simp [e]), fun l => absurd l (by simp [e])⟩
      · by_cases x : j = i
        · subst x; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, x] using own j
      · by_cases x : j = i
        · subst x; simp [goes]
        · simpa [goes, x] using told j
    | tells i h =>
      have hi : (s.pc i).holds := by simp [h, Pc.holds]
      refine ⟨fun j => ?_, fun _ _ => rfl, fun j e _ => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases x : j = i
        · subst x; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, x] using own j
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · exact absurd (one (by simp only [goes, x, ite_false] at e; simp [e, Pc.holds]) hi) x
    | looksLast i h =>
      refine ⟨fun j => ?_, fun j a => ?_, fun j _ l => absurd l (by simp), fun l => absurd l (by simp)⟩
      · by_cases x : j = i
        · subst x; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, x] using own j
      · exact told i (.inl h)
    | goesOn i h =>
      have hi : (s.pc i).holds := by simp [h, Pc.holds]
      refine ⟨fun j => ?_, fun j e => ?_, fun j e _ => ?_, fun _ => ⟨i, by simp [goes_self, Pc.isAtIt]⟩⟩
      · by_cases x : j = i
        · subst x; have := own j; simp_all [goes, Pc.holds]
        · simpa [goes, x] using own j
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · simp only [goes, x, ite_false] at e
          exact absurd (one (by rcases e with e | e <;> simp [e, Pc.holds]) hi) x
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · exact absurd (one (by simp only [goes, x, ite_false] at e; simp [e, Pc.holds]) hi) x
    | givesLast i h =>
      have hi : (s.pc i).holds := by simp [h, Pc.holds]
      have stays {k : Nat} (n : s.pc k ≠ .lastLooked) : goes s i .out k = s.pc k := goes_other s _ (other h n)
      refine ⟨fun j => ?_, fun j => ?_, fun j e _ => ?_, fun l => ?_⟩
      · by_cases x : j = i
        · subst x; simp [goes, Pc.holds]
        · simp only [goes, x, ite_false]
          exact ⟨fun a => absurd (one a hi) x, fun a => by simp at a⟩
      · by_cases x : j = i
        · subst x; simp [goes]
        · simpa [goes, x] using told j
      · by_cases x : j = i
        · subst x; simp [goes] at e
        · exact absurd (one (by simp only [goes, x, ite_false] at e; simp [e, Pc.holds]) hi) x
      · obtain ⟨k, hk⟩ := late i h l
        exact ⟨k, by simp only; rw [stays (by rcases hk with hk | hk <;> simp [hk])]; rcases hk with hk | hk <;> simp [hk, Pc.isAtIt]⟩

/-- **Theorem.** As long as anything stands in the line, a thread is at it: it has the lock and looks there before it does anything
else, or gets the lock next, or tries to, or looks. -/
theorem somebody_is_at_the_line {s : State} (h : Reachable s) (l : 0 < s.line) : ∃ i, (s.pc i).isAtIt := (inv h).seen l

/-- **Theorem.** When no thread is, all that was handed in is done. -/
theorem nothing_is_left_in_the_line {s : State} (h : Reachable s) (q : ∀ i, ¬ (s.pc i).isAtIt) : s.line = 0 := by
  apply Classical.byContradiction
  intro n
  obtain ⟨i, a⟩ := somebody_is_at_the_line h (Nat.pos_of_ne_zero n)
  exact q i a

/-- What a reachable state may come to by one step that isn't the code's. -/
def Left (s : State) : Prop := 0 < s.line ∧ ∀ i, ¬ (s.pc i).isAtIt

theorem on {s s' : State} (h : Reachable s) (st : Step s s') : Reachable s' := h.step st

/-- **Control.** If whoever won't look again didn't say so before he looks for the last time (`others_wait`), an entry would be
left: it's handed in after that look, and its thread finds the lock taken and leaves it to the one who has it. -/
theorem bug_one_falls_asleep_without_a_word :
    ∃ s, Reachable s ∧ s.pc 0 = .lastLooked ∧ s.pc 1 = .pushed ∧ s.owner = some 0 ∧
      -- without the word, `s.wait` would be false, and thread 1 would go on so:
      Left { s with owner := none, pc := fun _ => .out } := by
  have h : Reachable _ := .init
  have h := on h (.comes 0 rfl)
  have h := on h (.gets 0 rfl rfl)
  have h := on h (.tells 0 rfl)
  have h := on h (.looksLast 0 rfl)
  have h := on h (.push 1 rfl)
  exact ⟨_, h, rfl, rfl, rfl, by decide, fun i => by simp [Pc.isAtIt]⟩

/-- **Control.** If whoever has given the lock back didn't look once more, the same would happen without anybody asleep. -/
theorem bug_nobody_looks_once_more :
    ∃ s, Reachable s ∧ s.pc 0 = .empty ∧ s.pc 1 = .out ∧ s.wait = false ∧ s.owner = some 0 ∧
      Left { s with owner := none, pc := fun _ => .out } := by
  have h : Reachable _ := .init
  have h := on h (.comes 0 rfl)
  have h := on h (.gets 0 rfl rfl)
  have h := on h (.finds 0 rfl rfl)
  have h := on h (.push 1 rfl)
  have h := on h (.needNot 1 rfl rfl)
  have h := on h (.taken 1 0 rfl rfl)
  exact ⟨_, h, rfl, rfl, rfl, rfl, by decide, fun i => by simp [Pc.isAtIt]⟩

#print axioms somebody_is_at_the_line
#print axioms nothing_is_left_in_the_line
#print axioms bug_one_falls_asleep_without_a_word
#print axioms bug_nobody_looks_once_more
end TaskLine

namespace TaskWakeups

/-- The sleeping worker that looks again by itself (`State::looker`). -/
inductive Looker where
  | none
  /-- When the clock may allow one more of the queued tasks. -/
  | byClock
  /-- After `WAITS_FOR`, whether anybody has taken a task out of the row since: `given` had been by then. -/
  | byRow (g : Nat)
deriving DecidableEq

structure State where
  /-- Whether a thread has the manager's lock and has something to do with it, before the end of its hold (`gives_out`). -/
  held : Bool := false
  /-- Whether a `lean` runs, or has run (`TaskManager::lean_runs`). -/
  lean : Bool
  queued : Nat := 0
  /-- How many of them may run now: what `State::next` says when it's asked for one after the other. -/
  may : Nat := 0
  /-- Whether the clock will allow one more later on, though nothing else changes. -/
  timed : Bool := false
  /-- Whether the clock has allowed those that may run, and nobody has asked since. -/
  due : Bool := false
  /-- How many tasks are settled and no worker has them yet (`State::decided`), and how many have left that row. -/
  row : Nat := 0
  given : Nat := 0
  /-- Workers that have a task: they run it, or are about to. -/
  atWork : Nat := 0
  /-- Workers that have asked what they do next and aren't told yet (`TaskManager::back`, but for new ones, which are in `starting`
  until then). -/
  back : Nat := 0
  /-- Those that were given a task while they slept and haven't said yet that they're awake; and new threads (together
  `State::coming`). -/
  woken : Nat := 0
  starting : Nat := 0
  sleepers : Nat := 0
  /-- Workers that give their memory back. -/
  away : Nat := 0
  looker : Looker := .none
  /-- Whether the system has refused a thread at the end of the last hold. -/
  refused : Bool := false

/-- A worker has asked, or is on its way. -/
def comes (s : State) : Prop := 0 < s.back + s.woken + s.starting
instance (s : State) : Decidable (comes s) := inferInstanceAs (Decidable (_ < _))

/-! ## The end of a hold (`TaskManager::gives_out`) -/

/-- `spawn_worker`: the system gives a thread if it's `ok`, or if no worker has a task and none is on its way (spec 010 FR91: then
it's waited for, and if there's none in the end, that ends the process). -/
def spawn (ok : Bool) (s : State) : State :=
  if ok = true ∨ (s.atWork = 0 ∧ ¬ comes s) then { s with starting := s.starting + 1 } else { s with refused := true }

/-- `gives_to`: a sleeper gets the first of the row. It may be the one that looks again by itself, `up`, and is if there's no
other. -/
def give (up : Bool) (s : State) : State :=
  { s with row := s.row - 1, given := s.given + 1, atWork := s.atWork + 1, woken := s.woken + 1, sleepers := s.sleepers - 1
           looker := if up = true ∨ s.sleepers = 1 then .none else s.looker }

/-- What the end of a hold depends on and isn't said here. -/
structure Choice where
  /-- Whether the queue is asked though that isn't needed. -/
  all : Bool
  /-- How many of those that may run live, and whether the clock will allow another one later on. -/
  alive : Nat
  timed : Bool
  /-- Whether the row is left to those that ask next (`State::crowd`, `one_waits`, `computing`). -/
  crowded : Bool
  up : Bool
  ok : Bool
  ok' : Bool

/-- `settles_all`, and `looks_again` if the clock may allow one later on. Not asked for where all seats are taken and somebody
looks by then, or no `lean` runs: the clock alone could allow one there. -/
def settles (c : Choice) (s : State) : State :=
  if c.all = false ∧ (s.may = 0 ∨ s.due = true) ∧ (s.looker ≠ .none ∨ s.lean = false) then s else
  let s := { s with row := s.row + min c.alive s.may, queued := s.queued - s.may, may := 0, due := false, timed := c.timed }
  if s.lean = true ∧ s.timed = true ∧ 0 < s.queued ∧ s.looker = .none then
    if 0 < s.sleepers then { s with looker := .byClock } else if s.away = 0 then spawn c.ok s else s
  else s

/-- The row: left to those that ask next, with a sleeper that looks after it (`looks_after_the_row`), or its first given to a
sleeper or, with a new thread that comes for it, to be asked for. -/
def handsOut (c : Choice) (s : State) : State :=
  if s.row = 0 then s
  else if c.crowded = true then
    match s.looker with
    | .byRow _ => s
    | _ => if 0 < s.sleepers then { s with looker := .byRow s.given } else spawn c.ok' s
  else if 0 < s.sleepers then give c.up s else spawn c.ok' s

def givesOut (c : Choice) (s : State) : State :=
  let s := { s with refused := false }
  if (s.row = 0 ∧ s.queued = 0) ∨ comes s then s else handsOut c (settles c s)

/-! ## What happens in a hold before that -/

/-- What a worker says of itself when it asks (`Asks`), and what the answer depends on. -/
inductive Asks where
  | runsOn | mayRest | sweeps | ends (ok : Bool)

structure One where
  /-- How many dead ones come first, whether one that lives comes then, and how many may run after it. -/
  dead : Nat
  lives : Bool
  left : Nat
  timed : Bool
  /-- Whether the worker has to give its memory back, if there's nothing for it. -/
  epoch : Bool

/-- `settles_next`: the queued task that comes next leaves the queue, if one may run. Whether one lives. -/
def next (o : One) (s : State) : State × Bool :=
  if o.lives = true ∧ o.dead < s.may then
    ({ s with queued := s.queued - o.dead - 1, may := min o.left (s.may - o.dead - 1), due := false, timed := o.timed }, true)
  else ({ s with queued := s.queued - s.may, may := 0, due := false, timed := o.timed }, false)

/-- The worker gets the first of the row, or what was settled just now (`got`); else it gives its memory back, or sleeps. -/
def runs (o : One) (s : State) (got : Bool) : State :=
  if 0 < s.row then { s with row := s.row - 1 + got.toNat, given := s.given + 1, atWork := s.atWork + 1 }
  else if got = true then { s with atWork := s.atWork + 1 }
  else if o.epoch = true then { s with away := s.away + 1 }
  else { s with sleepers := s.sleepers + 1 }

/-- `settle` after `settles_next`, which has settled one or not (`got`). -/
def told (a : Asks) (o : One) (n : State) (got : Bool) : State :=
  match a with
  | .runsOn => runs o n got
  | .mayRest => if comes n then { n with row := n.row + got.toNat, sleepers := n.sleepers + 1 } else runs o n got
  | .sweeps => { n with row := n.row + got.toNat, away := n.away + 1 }
  | .ends ok =>
    if n.row + got.toNat = 0 ∨ comes n ∨ 0 < n.sleepers then { n with row := n.row + got.toNat }
    else if ok = true ∨ n.atWork = 0 then { n with row := n.row + got.toNat, starting := n.starting + 1 }
    else runs o { n with row := n.row + got.toNat } false

/-- `settle`: the answer for a worker that isn't counted among those that ask any more. -/
def answer (a : Asks) (o : One) (s : State) : State := told a o (next o s).1 (next o s).2

inductive Kind where
  /-- A step of one that has asked, is on its way, or looks after the row. -/
  | own
  | other
  /-- A worker that gives its memory back, or did: once for each `collect_all`, for each time that it was idle for long, and for each time that
  a run that it had worked for has ended, or that what it left is freed.
  -/
  | sweep

inductive Step : Kind → State → State → Prop where
  -- a worker's task has ended, or it has given its memory back: it counts itself before anybody can see that, whoever has the lock
  | asks {s} (h : 0 < s.atWork) : Step .other s { s with atWork := s.atWork - 1, back := s.back + 1 }
  | asksAgain {s} (h : 0 < s.away) : Step .sweep s { s with away := s.away - 1, back := s.back + 1 }
  -- a thread gets the lock; it does what was handed in, one after the other, and what it came for; and then comes the end of its hold
  | takes {s} (h : s.held = false) : Step .other s { s with held := true }
  | ends {s} (h : s.held = true) (c : Choice) : Step .other s { givesOut c s with held := false }
  -- `Later::before_unlock`, right after that: a task that had waited has its seat back, so fewer may run
  | sits {s} (m : Nat) (h : m ≤ s.may) : Step .other s { s with may := m }
  -- `does`, `starts`: `n` tasks are queued; one waits for a task or something else, or goes on; a session ends; and `m` may run then
  | queues {s} (h : s.held = true) (n m : Nat) (t d : Bool) (l : d = true → s.lean = true) :
      Step .other s { s with queued := s.queued + n, may := min m (s.queued + n), due := d, timed := t }
  | changes {s} (h : s.held = true) (n m : Nat) (t d : Bool) (l : d = true → s.lean = true) :
      Step .other s { s with queued := s.queued - n, may := min m (s.queued - n), due := d, timed := t }
  -- `entry_ends`, once one of these is done (spec 010 FR110): `n` of those that may run leave the queue for the row, or are dead (`k` live)
  | begins {s} (h : s.held = true) (n k m : Nat) (t : Bool) (i : n ≤ s.may) (j : k ≤ n) :
      Step .other s { s with row := s.row + k, queued := s.queued - n, may := min m (s.queued - n), due := false, timed := t }
  -- `settle` for one that has asked (its task's seat is free by then, so more may run), and for a new thread
  | answers {s} (h : s.held = true) (b : 0 < s.back) (m : Nat) (a : Asks) (o : One) :
      Step .own s (answer a o { s with back := s.back - 1, may := min m s.queued })
  | news {s} (h : s.held = true) (b : 0 < s.starting) (o : One) : Step .own s (answer .runsOn o { s with starting := s.starting - 1 })
  -- `Ended::is_here`
  | here {s} (h : s.held = true) (b : 0 < s.woken) : Step .own s { s with woken := s.woken - 1 }
  -- `looks`
  | looks {s} (h : s.held = true) (g : Nat) (l : s.looker = .byRow g) (late : Bool) :
      Step .own s (if (s.given = g ∨ late = true) ∧ 0 < s.row then give true s else { s with looker := .none })
  | looksByTheClock {s} (h : s.held = true) (l : s.looker = .byClock) : Step .other s { s with looker := .none }
  -- the clock allows some
  | allows {s} (l : s.lean = true) (t : s.timed = true) (q : 0 < s.queued) (m : Nat) :
      Step .other s { s with may := min (m + 1) s.queued, due := true }
  -- `worker_main`: one has been idle for long; `tell_workers`: one is woken for a run's end; `sleepers_sweep`
  | idles {s} (h : s.held = true) (b : 0 < s.sleepers) (up : Bool) :
      Step .sweep s { s with sleepers := s.sleepers - 1, away := s.away + 1
                             looker := if up = true ∨ s.sleepers = 1 then .none else s.looker }
  | sweeps {s} (h : s.held = true) : Step .sweep s { s with sleepers := 0, away := s.away + s.sleepers, looker := .none }
  -- `keep_or_init_task_manager`
  | lean {s} (h : s.held = true) : Step .other s { s with lean := true, looker := if s.looker = .byClock then .none else s.looker }

inductive Reachable (lean : Bool) : State → Prop where
  | init : Reachable lean { lean }
  | step {k s s'} (h : Reachable lean s) (st : Step k s s') : Reachable lean s'

/-! ## What holds at the end of each hold -/

/-- What each step keeps, whatever the end of its hold does. -/
structure Sound (s : State) : Prop where
  fits : s.may ≤ s.queued
  sleeps : s.looker ≠ .none → 0 < s.sleepers
  clocked : s.due = true → s.lean = true

structure Good (s : State) : Prop extends Sound s where
  /-- What's settled has somebody who comes for it, or looks after it; or the system refused a thread, and a worker has a task: it
  takes this one next. -/
  served : 0 < s.row → comes s ∨ (∃ g, s.looker = .byRow g) ∨ (s.refused = true ∧ 0 < s.atWork)
  looked : 0 < s.may → comes s ∨ s.due = true
  watched : s.lean = true → s.timed = true ∨ s.due = true → 0 < s.queued →
    comes s ∨ s.looker ≠ .none ∨ 0 < s.away ∨ (s.refused = true ∧ 0 < s.atWork)

/-- `settles` and `looks_again`: after it no more may run than the clock may allow, and who has to look is there. -/
structure Settled (s : State) : Prop extends Sound s where
  looked : 0 < s.may → s.due = true
  watched : s.lean = true → s.timed = true ∨ s.due = true → 0 < s.queued →
    comes s ∨ s.looker ≠ .none ∨ 0 < s.away ∨ (s.refused = true ∧ 0 < s.atWork)

theorem settles_settled (c : Choice) (s : State) (h : Sound s) : Settled (settles c s) := by
  obtain ⟨fits, sleeps, clocked⟩ := h
  unfold settles
  split
  · rename_i e
    exact { fits, sleeps, clocked, looked := fun m => e.2.1.resolve_left (by omega)
            watched := fun l _ _ => .inr (.inl (e.2.2.resolve_right (by simp [l]))) }
  · simp only
    split
    · rename_i e
      split
      · rename_i p
        exact { fits := Nat.zero_le _, sleeps := fun _ => p, clocked := by simp, looked := by simp, watched := fun _ _ _ => .inr (.inl (by simp)) }
      · split
        · unfold spawn
          split
          · exact { fits := Nat.zero_le _, sleeps := fun n => absurd e.2.2.2 n, clocked := by simp, looked := by simp
                    watched := fun _ _ _ => .inl (by unfold comes; simp only; omega) }
          · rename_i r
            exact { fits := Nat.zero_le _, sleeps := fun n => absurd e.2.2.2 n, clocked := by simp, looked := by simp
                    watched := fun _ _ _ => by
                      unfold comes at r ⊢; simp only at r ⊢
                      by_cases k : 0 < s.back + s.woken + s.starting
                      · exact .inl k
                      · exact .inr (.inr (.inr ⟨trivial, by omega⟩)) }
        · exact { fits := Nat.zero_le _, sleeps := fun n => absurd e.2.2.2 n, clocked := by simp, looked := by simp
                  watched := fun _ _ _ => .inr (.inr (.inl (by simp only at *; omega))) }
    · rename_i e
      exact { fits := Nat.zero_le _, sleeps, clocked := by simp, looked := by simp
              watched := fun l t q => .inr (.inl fun n => e ⟨l, by simpa using t, q, n⟩) }

theorem handsOut_good (c : Choice) (s : State) (h : Settled s) : Good (handsOut c s) := by
  obtain ⟨⟨fits, sleeps, clocked⟩, looked, watched⟩ := h
  have spawned : Good (spawn c.ok' s) := by
    unfold spawn
    split
    · have k : comes { s with starting := s.starting + 1 } := by unfold comes; simp only; omega
      exact { fits, sleeps, clocked, served := fun _ => .inl k, looked := fun _ => .inl k, watched := fun _ _ _ => .inl k }
    · rename_i r
      by_cases k : comes s
      · have k : comes { s with refused := true } := k
        exact { fits, sleeps, clocked, served := fun _ => .inl k, looked := fun _ => .inl k, watched := fun _ _ _ => .inl k }
      · have p : 0 < s.atWork := by
          rcases Nat.eq_zero_or_pos s.atWork with z | z
          · exact absurd (.inr ⟨z, k⟩) r
          · exact z
        exact { fits, sleeps, clocked, served := fun _ => .inr (.inr ⟨rfl, p⟩), looked := fun m => .inr (looked m)
                watched := fun _ _ _ => .inr (.inr (.inr ⟨rfl, p⟩)) }
  unfold handsOut
  split
  · rename_i e
    exact { fits, sleeps, clocked, served := fun r => absurd r (by omega), looked := fun m => .inr (looked m), watched }
  · split
    · split
      · rename_i g e
        exact { fits, sleeps, clocked, served := fun _ => .inr (.inl ⟨g, e⟩), looked := fun m => .inr (looked m), watched }
      · split
        · rename_i p
          exact { fits, sleeps := fun _ => p, clocked, served := fun _ => .inr (.inl ⟨_, rfl⟩), looked := fun m => .inr (looked m)
                  watched := fun _ _ _ => .inr (.inl (by simp)) }
        · exact spawned
    · split
      · rename_i p
        have k : comes (give c.up s) := by unfold comes give; simp only; omega
        refine { fits := fits, sleeps := ?_, clocked := clocked, served := fun _ => .inl k, looked := fun _ => .inl k, watched := fun _ _ _ => .inl k }
        unfold give; simp only
        split
        · intro n; exact absurd rfl n
        · rename_i u; intro _; omega
      · exact spawned

theorem givesOut_good (c : Choice) (s : State) (h : Sound s) : Good (givesOut c s) := by
  obtain ⟨fits, sleeps, clocked⟩ := h
  unfold givesOut
  simp only
  split
  · rename_i e
    rcases e with ⟨r, q⟩ | e
    · exact { fits, sleeps, clocked, served := fun h => absurd h (by simp only; omega), looked := fun h => absurd h (by simp only; omega)
              watched := fun _ _ h => absurd h (by simp only; omega) }
    · exact { fits, sleeps, clocked, served := fun _ => .inl e, looked := fun _ => .inl e, watched := fun _ _ _ => .inl e }
  · exact handsOut_good c _ (settles_settled c _ ⟨fits, sleeps, clocked⟩)

theorem next_sound (o : One) (s : State) (h : Sound s) : Sound (next o s).1 := by
  obtain ⟨fits, sleeps, _⟩ := h
  unfold next
  split
  · exact ⟨by simp only; omega, sleeps, by simp⟩
  · exact ⟨Nat.zero_le _, sleeps, by simp⟩

theorem answer_held (a : Asks) (o : One) (s : State) : (answer a o s).held = s.held := by
  unfold answer told runs next; cases a <;> simp only <;> (repeat' split) <;> rfl

theorem runs_sound (o : One) (s : State) (got : Bool) (h : Sound s) : Sound (runs o s got) := by
  obtain ⟨fits, sleeps, clocked⟩ := h
  unfold runs
  repeat' split
  all_goals exact ⟨fits, fun l => by have := sleeps l; simp only; omega, clocked⟩

theorem answer_sound (a : Asks) (o : One) (s : State) (h : Sound s) : Sound (answer a o s) := by
  have n := next_sound o s h
  have r := runs_sound o _ (next o s).2 n
  have r' := runs_sound o { (next o s).1 with row := (next o s).1.row + (next o s).2.toNat } false ⟨n.fits, n.sleeps, n.clocked⟩
  obtain ⟨fits, sleeps, clocked⟩ := n
  cases a with
  | runsOn => exact r
  | mayRest =>
    unfold answer told; simp only; split
    · exact ⟨fits, fun l => by have := sleeps l; simp only; omega, clocked⟩
    · exact r
  | sweeps => exact ⟨fits, sleeps, clocked⟩
  | ends ok =>
    unfold answer told; simp only; split
    · exact ⟨fits, sleeps, clocked⟩
    · split
      · exact ⟨fits, sleeps, clocked⟩
      · exact r'

theorem Good.of {s t : State} (h : Good s) (e : t = { s with held := t.held }) : Good t := by
  obtain ⟨⟨fits, sleeps, clocked⟩, served, looked, watched⟩ := h
  rw [e]; exact { fits, sleeps, clocked, served, looked, watched }

/-- `Sound` holds always, and `Good` while nobody has the lock. -/
theorem inv {lean : Bool} {s : State} (h : Reachable lean s) : Sound s ∧ (s.held = false → Good s) := by
  induction h with
  | init =>
    have : Good { lean } :=
      { fits := Nat.le_refl _, sleeps := by simp, clocked := by simp, served := by simp, looked := by simp, watched := by simp }
    exact ⟨this.toSound, fun _ => this⟩
  | @step k s t _ st ih =>
    obtain ⟨so, good⟩ := ih
    -- one comes from here on
    have on {t : State} (h : Sound t) (k : comes t) : Sound t ∧ (t.held = false → Good t) :=
      ⟨h, fun _ => { h with served := fun _ => .inl k, looked := fun _ => .inl k, watched := fun _ _ _ => .inl k }⟩
    -- the lock is still held
    have within {t : State} (h : t.held = true) (so : Sound t) : Sound t ∧ (t.held = false → Good t) := ⟨so, fun n => by rw [h] at n; cases n⟩
    cases st with
    | asks | asksAgain => exact on ⟨so.fits, so.sleeps, so.clocked⟩ (by unfold comes; simp only; omega)
    | takes h => exact within rfl ⟨so.fits, so.sleeps, so.clocked⟩
    | ends h c =>
      have g : Good { givesOut c _ with held := false } := (givesOut_good c _ so).of rfl
      exact ⟨g.toSound, fun _ => g⟩
    | sits m l =>
      refine ⟨⟨Nat.le_trans l so.fits, so.sleeps, so.clocked⟩, fun n => ?_⟩
      have g := good n
      exact { fits := Nat.le_trans l so.fits, sleeps := so.sleeps, clocked := so.clocked, served := g.served
              looked := fun p => g.looked (Nat.lt_of_lt_of_le p l), watched := g.watched }
    | queues h _ _ _ _ l | changes h _ _ _ _ l => exact within h ⟨by simp only; omega, so.sleeps, l⟩
    | begins h => exact within h ⟨by simp only; omega, so.sleeps, by simp⟩
    | answers h _ m a o => exact within (by rw [answer_held]; exact h) (answer_sound a o _ ⟨by simp only; omega, so.sleeps, so.clocked⟩)
    | news h _ o => exact within (by rw [answer_held]; exact h) (answer_sound .runsOn o _ ⟨so.fits, so.sleeps, so.clocked⟩)
    | here h => exact within h ⟨so.fits, so.sleeps, so.clocked⟩
    | looks h =>
      split
      · exact within h ⟨so.fits, by simp [give], so.clocked⟩
      · exact within h ⟨so.fits, by simp, so.clocked⟩
    | looksByTheClock h => exact within h ⟨so.fits, by simp, so.clocked⟩
    | allows l t q m =>
      have so' : Sound { s with may := min (m + 1) s.queued, due := true } := ⟨Nat.min_le_right _ _, so.sleeps, fun _ => l⟩
      exact ⟨so', fun n =>
        { so' with served := (good n).served, looked := fun _ => .inr rfl, watched := fun _ _ _ => (good n).watched l (.inl t) q }⟩
    | idles h b up =>
      refine within h ⟨so.fits, ?_, so.clocked⟩
      simp only; split
      · intro n; exact absurd rfl n
      · rename_i u; intro _; omega
    | sweeps h => exact within h ⟨so.fits, by simp, so.clocked⟩
    | lean h =>
      refine within h ⟨so.fits, ?_, fun _ => rfl⟩
      simp only; split
      · intro n; exact absurd rfl n
      · exact so.sleeps

/-- **Theorem.** While a task is settled and nobody has the lock, somebody comes for it: one that has asked, is on its way or looks
after the row, takes the lock (`t`) and does its step (`u`). Or the system has refused a thread at the end of the last hold, and a
worker has a task: it asks when that has ended, and gets this one. -/
theorem one_goes_on {lean : Bool} {s : State} (h : Reachable lean s) (free : s.held = false) (r : 0 < s.row) :
    (∃ t u, Step .other s t ∧ Step .own t u) ∨ (s.refused = true ∧ 0 < s.atWork) := by
  rcases ((inv h).2 free).served r with k | ⟨g, l⟩ | k
  · left
    unfold comes at k
    by_cases b : 0 < s.back
    · exact ⟨_, _, .takes free, .answers (s := { s with held := true }) rfl b 0 .runsOn ⟨0, false, 0, false, false⟩⟩
    · by_cases w : 0 < s.woken
      · exact ⟨_, _, .takes free, .here (s := { s with held := true }) rfl w⟩
      · exact ⟨_, _, .takes free, .news (s := { s with held := true }) rfl (by simp only; omega) ⟨0, false, 0, false, false⟩⟩
  · exact .inl ⟨_, _, .takes free, .looks (s := { s with held := true }) rfl g l false⟩
  · exact .inr k

/-- **Theorem.** While a queued task may run and nobody has the lock, a worker has asked or is on its way, or the clock has allowed
it: then one that sleeps looks by the clock, or one that gives its memory back asks after that, or the system has refused a thread,
and a worker with a task asks when that has ended. -/
theorem one_comes_for_the_queue {lean : Bool} {s : State} (h : Reachable lean s) (free : s.held = false) (m : 0 < s.may) :
    comes s ∨ (s.due = true ∧ (s.looker ≠ .none ∨ 0 < s.away ∨ (s.refused = true ∧ 0 < s.atWork))) := by
  have i := (inv h).2 free
  rcases i.looked m with k | d
  · exact .inl k
  · rcases i.watched (i.clocked d) (.inr d) (Nat.lt_of_lt_of_le m i.fits) with k | k
    · exact .inl k
    · exact .inr ⟨d, k⟩

/-! ## Whatever the others do, each settled task gets a worker -/

/-- How often the one that looks after the row looks yet: once more if one has been taken since it began to. -/
def toLook (l : Looker) (now : Nat) : Nat :=
  match l with
  | .byRow g => if g = now then 1 else 3
  | _ => 0

theorem toLook_next (l : Looker) (g : Nat) : toLook l (g + 1) ≤ toLook l g + 2 := by
  cases l <;> simp only [toLook] <;> (repeat' split) <;> omega

theorem settles_sleepers (c : Choice) (s : State) : (settles c s).sleepers = s.sleepers := by
  unfold settles spawn; simp only; repeat' split
  all_goals rfl

def Looker.isByRow : Looker → Bool
  | .byRow _ => true
  | _ => false

/-- What those that come have to do at most until one of them takes the first of the row, but for whether anybody comes. -/
def about (s : State) : Nat := 3 * s.atWork + 3 * s.back + 3 * s.woken + s.starting + toLook s.looker s.given

/-- How many steps those that come take at most until one of them takes the first of the row. -/
def toGo (s : State) : Nat := about s + if comes s ∨ s.looker.isByRow = true then 0 else 2

theorem toGo_comes {s : State} (k : comes s) : toGo s = about s := by unfold toGo; rw [ite_eq_left (.inl k)]; rfl
theorem toGo_most (s : State) : toGo s ≤ about s + 2 := by unfold toGo; split <;> omega
theorem toGo_least (s : State) : about s ≤ toGo s := by unfold toGo; omega
theorem toGo_nobody {s : State} (k : ¬ comes s) (l : s.looker.isByRow = false) : toGo s = about s + 2 := by
  unfold toGo; rw [ite_eq_right (by simp [k, l])]

/-- Tasks leave the row at its front only, and are counted then. -/
def Goes (s s' : State) : Prop := s.given ≤ s'.given ∧ s.row + s.given ≤ s'.row + s'.given

theorem Goes.refl (s : State) : Goes s s := ⟨Nat.le_refl _, Nat.le_refl _⟩
theorem Goes.trans {a b c : State} (x : Goes a b) (y : Goes b c) : Goes a c := ⟨Nat.le_trans x.1 y.1, Nat.le_trans x.2 y.2⟩

theorem goes_spawn (ok : Bool) (s : State) : Goes s (spawn ok s) := by unfold spawn; split <;> exact .refl _

theorem goes_give (up : Bool) (s : State) (h : 0 < s.row) : Goes s (give up s) := by
  unfold give Goes; simp only; omega

theorem goes_settles (c : Choice) (s : State) : Goes s (settles c s) := by
  have g : Goes s { s with row := s.row + min c.alive s.may, queued := s.queued - s.may, may := 0, due := false, timed := c.timed } :=
    ⟨Nat.le_refl _, by simp only; omega⟩
  unfold settles; split
  · exact .refl _
  · simp only; split
    · split
      · exact g
      · split
        · exact g.trans (goes_spawn ..)
        · exact g
    · exact g

theorem goes_handsOut (c : Choice) (s : State) : Goes s (handsOut c s) := by
  unfold handsOut; split
  · exact .refl _
  · split
    · split
      · exact .refl _
      · split
        · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · exact goes_spawn ..
    · split
      · exact goes_give _ _ (by omega)
      · exact goes_spawn ..

theorem goes_givesOut (c : Choice) (s : State) : Goes s (givesOut c s) := by
  unfold givesOut; simp only; split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact Goes.trans (b := settles c { s with refused := false }) (goes_settles c { s with refused := false }) (goes_handsOut ..)

theorem goes_runs (o : One) (s : State) (got : Bool) : Goes s (runs o s got) := by
  unfold runs Goes; split
  · simp only; omega
  · split
    · simp only; omega
    · split <;> (simp only; omega)

theorem Goes.of {s t u : State} (x : Goes t u) (g : t.given = s.given) (r : t.row = s.row) : Goes s u := by unfold Goes at *; omega

theorem goes_told (a : Asks) (o : One) (n : State) (got : Bool) : Goes n (told a o n got) := by
  have plus : ∀ m : State, m.given = n.given → m.row = n.row + got.toNat → Goes n m := fun m g r => by unfold Goes; omega
  cases a with
  | runsOn => exact goes_runs ..
  | mayRest =>
    unfold told; simp only; split
    · exact plus _ rfl rfl
    · exact goes_runs ..
  | sweeps => exact plus _ rfl rfl
  | ends ok =>
    unfold told; simp only; split
    · exact plus _ rfl rfl
    · split
      · exact plus _ rfl rfl
      · have x := goes_runs o { n with row := n.row + got.toNat } false
        unfold Goes at *; simp only at x; omega

/-- What `next` leaves as it is. -/
theorem next_same (o : One) (s : State) : (next o s).1.given = s.given ∧ (next o s).1.row = s.row ∧ (next o s).1.looker = s.looker ∧
    (next o s).1.atWork = s.atWork ∧ (next o s).1.back = s.back ∧ (next o s).1.woken = s.woken ∧ (next o s).1.starting = s.starting := by
  unfold next; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem goes_answer (a : Asks) (o : One) (s : State) : Goes s (answer a o s) := by
  have ⟨g, r, _⟩ := next_same o s
  exact Goes.trans (b := (next o s).1) (by unfold Goes; omega) (goes_told ..)

theorem goes_step {k : Kind} {s s' : State} (st : Step k s s') : Goes s s' := by
  cases st with
  | ends h c => exact goes_givesOut c s
  | answers h b m a o => exact (goes_answer a o { s with back := s.back - 1, may := min m s.queued }).of rfl rfl
  | news h b o => exact (goes_answer .runsOn o { s with starting := s.starting - 1 }).of rfl rfl
  | looks h g l late =>
    split
    · rename_i e; exact goes_give true s e.2
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | begins => exact ⟨Nat.le_refl _, by simp only; omega⟩
  | _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem toGo_give (up : Bool) (s : State) : toGo (give up s) ≤ about s + 8 := by
  have a := toLook_next s.looker s.given
  have k : comes (give up s) := by unfold comes give; simp only; omega
  rw [toGo_comes k]
  unfold about give; simp only
  split
  · have : toLook .none (s.given + 1) = 0 := rfl
    omega
  · omega

/-- The end of a hold: whoever comes after it has no more to do than before, but for what it has given out. -/
theorem toGo_givesOut (c : Choice) (s : State) (h : Sound s) : toGo (givesOut c s) ≤ toGo s + 8 * ((givesOut c s).given - s.given) := by
  have least := toGo_least s
  unfold givesOut; simp only
  split
  · exact Nat.le_add_right _ _
  · rename_i e
    have nobody : ¬ comes s := fun k => e (.inr k)
    have h' : Sound { s with refused := false } := ⟨h.fits, h.sleeps, h.clocked⟩
    have sl := settles_sleepers c { s with refused := false }
    by_cases l : s.looker.isByRow = true
    · -- one looks after the row: it still does, or was given the first of it
      have x : s.looker ≠ .none := fun x => by rw [x] at l; cases l
      have same : about (settles c { s with refused := false }) = about s ∧ (settles c { s with refused := false }).looker = s.looker ∧
          (settles c { s with refused := false }).given = s.given := by
        unfold settles; split
        · exact ⟨rfl, rfl, rfl⟩
        · simp only; rw [ite_eq_right (by simp [x])]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨a, lo, g⟩ := same
      have p : 0 < (settles c { s with refused := false }).sleepers := by rw [sl]; exact h.sleeps x
      generalize settles c { s with refused := false } = t at a lo g p
      have tt : toGo t = about s := by unfold toGo; rw [ite_eq_left (.inr (by rw [lo]; exact l))]; omega
      unfold handsOut
      split
      · omega
      · split
        · split
          · omega
          · rename_i n; rw [lo] at n
            cases y : s.looker <;> simp_all [Looker.isByRow]
        · have := toGo_give c.up t
          have : (give c.up t).given = t.given + 1 := rfl
          omega
    · -- nobody does yet
      have l : s.looker.isByRow = false := by simpa using l
      have two := toGo_nobody nobody l
      have zero : toLook s.looker s.given = 0 := by cases y : s.looker <;> simp_all [Looker.isByRow, toLook]
      -- after `settles`: as before, or a new thread is on its way, where none sleeps
      have same : (settles c { s with refused := false }).given = s.given ∧ (settles c { s with refused := false }).looker.isByRow = false ∧
          (about (settles c { s with refused := false }) = about s ∨
            (about (settles c { s with refused := false }) = about s + 1 ∧ comes (settles c { s with refused := false }) ∧ s.sleepers = 0)) := by
        unfold settles; split
        · exact ⟨rfl, l, .inl rfl⟩
        · simp only; split
          · rename_i e
            have n : s.looker = .none := e.2.2.2
            split
            · exact ⟨rfl, rfl, .inl (by unfold about; simp only [n, toLook])⟩
            · rename_i z
              split
              · unfold spawn; split
                · exact ⟨rfl, l, .inr ⟨by unfold about; simp only; omega, by unfold comes; simp only; omega, by omega⟩⟩
                · exact ⟨rfl, l, .inl rfl⟩
              · exact ⟨rfl, l, .inl rfl⟩
          · exact ⟨rfl, l, .inl rfl⟩
      obtain ⟨g, lo, a⟩ := same
      have sl : (settles c { s with refused := false }).sleepers = s.sleepers := sl
      generalize settles c { s with refused := false } = t at g lo a sl
      have most := toGo_most t
      have tz : toLook t.looker t.given = 0 := by cases y : t.looker <;> simp_all [Looker.isByRow, toLook]
      have t_most : toGo t ≤ toGo s := by
        rcases a with a | ⟨a, k, _⟩
        · omega
        · rw [toGo_comes k]; omega
      -- a new thread
      have sp : toGo (spawn c.ok' t) ≤ toGo s ∧ (spawn c.ok' t).given = t.given := by
        unfold spawn; split
        · refine ⟨?_, rfl⟩
          have k : comes { t with starting := t.starting + 1 } := by unfold comes; simp only; omega
          rw [toGo_comes k]
          have : about { t with starting := t.starting + 1 } = about t + 1 := by unfold about; simp only; omega
          omega
        · exact ⟨t_most, rfl⟩
      unfold handsOut
      split
      · omega
      · split
        · split
          · omega
          · split
            · rename_i p
              have a : about t = about s := by rcases a with a | ⟨_, _, z⟩ <;> omega
              have : toGo { t with looker := .byRow t.given } = about t + 1 := by
                unfold toGo; rw [ite_eq_left (.inr rfl)]
                unfold about; simp only [toLook, ite_true]
              omega
            · omega
        · split
          · have := toGo_give c.up t
            have : (give c.up t).given = t.given + 1 := rfl
            have a : about t = about s := by rcases a with a | ⟨_, _, z⟩ <;> omega
            omega
          · omega

theorem toGo_runs (o : One) (s : State) (got : Bool) : toGo (runs o s got) ≤ toGo s + 8 * ((runs o s got).given - s.given) ∨ s.row = 0 := by
  have a := toLook_next s.looker s.given
  have l := toGo_least s
  unfold runs; split
  · left
    refine Nat.le_trans (toGo_most _) ?_
    unfold about at *; simp only; omega
  · right; omega

/-- What a worker's answer leaves to do, where something is in the row. -/
theorem toGo_told (a : Asks) (o : One) (n : State) (got : Bool) (h : Sound n) (r : 0 < n.row) :
    toGo (told a o n got) ≤ toGo n + 8 * ((told a o n got).given - n.given) := by
  have run := (toGo_runs o n got).resolve_right (by omega)
  cases a with
  | runsOn => exact run
  | mayRest =>
    unfold told; simp only; split
    · exact Nat.le_add_right _ _
    · exact run
  | sweeps => exact Nat.le_add_right _ _
  | ends ok =>
    unfold told; simp only; split
    · exact Nat.le_add_right _ _
    · split
      · rename_i e _
        have k : comes { n with row := n.row + got.toNat, starting := n.starting + 1 } := by unfold comes; simp only; omega
        rw [toGo_comes k]
        have nobody : ¬ comes n := fun k => e (.inr (.inl k))
        have : about { n with row := n.row + got.toNat, starting := n.starting + 1 } = about n + 1 := by unfold about; simp only; omega
        by_cases l : n.looker.isByRow = true
        · exact absurd (h.sleeps fun x => by rw [x] at l; cases l) fun p => e (.inr (.inr p))
        · have := toGo_nobody nobody (by simpa using l); omega
      · have := (toGo_runs o { n with row := n.row + got.toNat } false).resolve_right (by simp only; omega)
        exact this

theorem toGo_answer (a : Asks) (o : One) (s : State) (h : Sound s) (r : 0 < s.row) : toGo (answer a o s) ≤ toGo s + 8 * ((answer a o s).given - s.given) := by
  have ⟨g, r', l, w, b, k, st⟩ := next_same o s
  have e : toGo (next o s).1 = toGo s := by unfold toGo about comes; simp only [g, l, w, b, k, st] <;> rfl
  have := toGo_told a o (next o s).1 (next o s).2 (next_sound o s h) (by omega)
  rw [e, g] at this; exact this

/-- **Theorem.** Each step of those that come, while something is in the row, takes the first of it or brings them nearer to that.
-/
theorem each_step_brings_it_nearer {lean : Bool} {s s' : State} (h : Reachable lean s) (st : Step .own s s') (r : 0 < s.row) :
    toGo s' + 1 ≤ toGo s + 10 * (s'.given - s.given) := by
  have i := (inv h).1
  have least := toGo_least s
  cases st with
  | answers h b m a o =>
    have so : Sound { s with back := s.back - 1, may := min m s.queued } := ⟨by simp only; omega, i.sleeps, i.clocked⟩
    have x := toGo_answer a o _ so r
    have most := toGo_most { s with back := s.back - 1, may := min m s.queued }
    have z : about { s with back := s.back - 1, may := min m s.queued } + 3 = about s := by unfold about; simp only; omega
    simp only at x; omega
  | news h p o =>
    have so : Sound { s with starting := s.starting - 1 } := ⟨i.fits, i.sleeps, i.clocked⟩
    -- (it takes the first of the row)
    have e : (answer .runsOn o { s with starting := s.starting - 1 }).given = s.given + 1 := by
      have ⟨g, r', _⟩ := next_same o { s with starting := s.starting - 1 }
      unfold answer told runs; simp only at r' g ⊢
      rw [ite_eq_left (by omega)]; simp only; omega
    have x := toGo_answer .runsOn o _ so r
    have most := toGo_most { s with starting := s.starting - 1 }
    have z : about { s with starting := s.starting - 1 } + 1 = about s := by unfold about; simp only; omega
    simp only at x; omega
  | here h w =>
    have most := toGo_most { s with woken := s.woken - 1 }
    have z : about { s with woken := s.woken - 1 } + 3 = about s := by unfold about; simp only; omega
    omega
  | looks h g l late =>
    split
    · have x := toGo_give true s
      have : (give true s).given = s.given + 1 := rfl
      omega
    · rename_i e
      have q : g ≠ s.given := fun q => e ⟨.inl q.symm, r⟩
      have most := toGo_most { s with looker := .none }
      have z : about { s with looker := .none } + 3 = about s := by unfold about; simp only [l, toLook, ite_eq_right q]
      omega

/-- Neither does any step of the others put it off, but for those of workers that give their memory back or did (`Kind.sweep`). -/
theorem no_other_step_puts_it_off {lean : Bool} {s s' : State} (h : Reachable lean s) (st : Step .other s s') :
    toGo s' ≤ toGo s + 10 * (s'.given - s.given) := by
  have i := (inv h).1
  have least := toGo_least s
  cases st with
  | asks p =>
    have k : comes { s with atWork := s.atWork - 1, back := s.back + 1 } := by unfold comes; simp only; omega
    rw [toGo_comes k]
    have : about { s with atWork := s.atWork - 1, back := s.back + 1 } = about s := by unfold about; simp only; omega
    omega
  | ends h c =>
    have y := toGo_givesOut c s i
    have e : toGo { givesOut c s with held := false } = toGo (givesOut c s) := rfl
    rw [e]
    exact Nat.le_trans y (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  | takes | sits | allows | queues | changes | begins => exact Nat.le_add_right _ _
  | looksByTheClock h l =>
    have e : toGo { s with looker := .none } = toGo s := by unfold toGo about comes; simp [l, toLook, Looker.isByRow]
    simp only; omega
  | lean h =>
    have e : toGo { s with lean := true, looker := if s.looker = .byClock then .none else s.looker } = toGo s := by
      unfold toGo about comes; simp only
      split
      · rename_i l; simp [l, toLook, Looker.isByRow]
      · rfl
    simp only; omega

/-- Steps in any order: `n` of them are ones of those that come. -/
inductive Mixed (lean : Bool) : Nat → State → State → Prop where
  | none {s} : Mixed lean 0 s s
  | own {n s s' s''} (st : Step .own s s') (more : Mixed lean n s' s'') : Mixed lean (n + 1) s s''
  | other {n s s' s''} (st : Step .other s s') (more : Mixed lean n s' s'') : Mixed lean n s s''

theorem goes_mixed {lean : Bool} {n : Nat} {s s' : State} (st : Mixed lean n s s') : Goes s s' := by
  induction st with
  | none => exact .refl _
  | own st _ ih | other st _ ih => exact (goes_step st).trans ih

/-- **Theorem.** However many tasks the others queue meanwhile, and whether those that run end or not: those that come take the
first of the row after `toGo s` steps of theirs at most, and so each task that is in it, one after the other. -/
theorem each_gets_its_turn {lean : Bool} {s s' : State} {n : Nat} (h : Reachable lean s) (st : Mixed lean n s s') (r : 0 < s.row) (long : toGo s < n) :
    s.given < s'.given := by
  induction st with
  | none => omega
  | @own n s t u st more ih =>
    have a := each_step_brings_it_nearer h st r
    have g := goes_step st
    have g' := goes_mixed more
    by_cases e : s.given < t.given
    · exact Nat.lt_of_lt_of_le e g'.1
    · unfold Goes at g
      have x := ih (h.step st) (by omega) (by omega)
      omega
  | @other n s t u st more ih =>
    have a := no_other_step_puts_it_off h st
    have g := goes_step st
    have g' := goes_mixed more
    by_cases e : s.given < t.given
    · exact Nat.lt_of_lt_of_le e g'.1
    · unfold Goes at g
      have x := ih (h.step st) (by omega) (by omega)
      omega

#print axioms each_step_brings_it_nearer
#print axioms no_other_step_puts_it_off
#print axioms each_gets_its_turn

/-! ## Controls -/

def calm : Choice := ⟨false, 1, false, false, false, true, true⟩
def nothing : One := ⟨0, false, 0, false, false⟩

/-- A new thread has run a task, and sleeps. -/
theorem oneAsleep : Reachable false { lean := false, given := 1, sleepers := 1 } := by
  have h : Reachable false _ := .init
  have h := h.step (.takes rfl)
  have h := h.step (.queues rfl 1 1 false false (by simp))
  have h := h.step (.ends rfl calm)
  have h := h.step (.takes rfl)
  have h := h.step (.news rfl (by decide) nothing)
  have h := h.step (.ends rfl calm)
  have h := h.step (.asks (by decide))
  have h := h.step (.takes rfl)
  have h := h.step (.answers rfl (by decide) 0 .runsOn nothing)
  exact h.step (.ends rfl calm)

/-- **Control.** If the end of a hold didn't see to what is settled (`gives_out`), a task would be left lying: a worker is given
one of two while it sleeps, and says that it's awake; nobody else comes for the other one. -/
theorem bug_the_one_that_wakes_sees_to_nobody :
    ∃ s, Reachable false s ∧ s.held = true ∧ 0 < s.row ∧ ¬ comes s ∧ s.looker = .none ∧ s.refused = false := by
  have h := oneAsleep
  have h := h.step (.takes rfl)
  have h := h.step (.queues rfl 2 2 false false (by simp))
  have h := h.step (.ends rfl ⟨true, 2, false, false, false, true, true⟩)
  have h := h.step (.takes rfl)
  have h := h.step (.here rfl (by decide))
  exact ⟨_, h, rfl, by decide, by unfold comes; decide, by decide, by decide⟩

/-- **Control.** If the row were left to those that ask next, and nobody looked whether they do (`looks_after_the_row`), a task
would be left lying. -/
theorem bug_the_row_is_left_to_nobody :
    ∃ s, Reachable false s ∧ s.held = false ∧ 0 < s.row ∧ ¬ comes s ∧ (∃ g, s.looker = .byRow g) ∧ s.refused = false ∧
      ¬ Good { s with looker := .none } := by
  have h := oneAsleep
  have h := h.step (.takes rfl)
  have h := h.step (.queues rfl 1 1 false false (by simp))
  have h := h.step (.ends rfl ⟨true, 1, false, true, false, true, true⟩)
  refine ⟨_, h, rfl, by decide, by unfold comes; decide, ⟨_, rfl⟩, by decide, fun g => ?_⟩
  rcases g.served (by decide) with k | ⟨_, k⟩ | k
  · exact absurd k (by unfold comes; decide)
  · exact absurd k (by simp)
  · exact absurd k.1 (by decide)

#print axioms one_goes_on
#print axioms one_comes_for_the_queue
#print axioms bug_the_one_that_wakes_sees_to_nobody
#print axioms bug_the_row_is_left_to_nobody
end TaskWakeups

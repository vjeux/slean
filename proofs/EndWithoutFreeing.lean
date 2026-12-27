/-!
# What the end of a process waits for (spec 044 FR53)

A process of slean's whose program has returned waits until its tasks have run, and Lake until its modules have, but not until a
thread has freed what it holds. So nobody joins the threads any more: under a lock it's noted of each that it has left its work for
good (the task manager's workers) or that it isn't at work (Lake's threads, which free what a module left after its end), and the end
goes by those counts. This file proves for any number of threads and tasks, and any order of their steps, from the moment on that
the end has begun, that this waits for the tasks that joining the threads waited for, and that it ends if they do:

* once all workers are past their work, none runs a task or will take one, and every task that was queued before the last one left
  has run (`nobody_works`, `nothing_is_left`); until then one of them has something to do (`a_worker_goes_on`);
* once none of Lake's threads is at work and nothing is queued, or nobody is left who would take it, no module starts
  (`no_module_starts`); until then one of them has something to do (`a_thread_goes_on`).

What's queued later, by code that goes on beside, runs if somebody is left to take it: so it was with joined threads.

A step is what a thread does with the lock held; for one of the task manager's workers that has asked or sleeps, whoever has the lock
does it (spec 010 FR107). A task that is settled to run next and that no worker has yet counts as queued here. One of Lake's threads
whose module the system refused a thread (spec 031 FR144) is at work until that module has run again: it waits for a slot meanwhile,
which another one's end gives it.

| here | in the code | as read |
|---|---|---|
| `takes`, `ends`, `leaves`: what a worker that asks is told | `engines/slean-rt-core/src/task.rs` `TaskManager::settle` | `1c9dcdab` |
| `takes`, `leaves`: one that sleeps gets something to run or is let go | `engines/slean-rt-core/src/task.rs` `TaskManager::gives_out` | `be3595f2` |
| `past` | `engines/slean-rt-core/src/task.rs` `TaskManager::lets_go` | `78d15c5b` |
| a worker asks until it's told to end, and takes nothing after that | `engines/slean-rt-core/src/task.rs` `TaskManager::worker_main` | `66ab021d` |
| no worker starts once the end has begun | `engines/slean-rt-core/src/task.rs` `TaskManager::spawn_worker` | `6f1b5280` |
| the end goes by `past` | `engines/slean-rt-core/src/task.rs` `TaskManager::shutdown` | `95c942df` |
| the same, `spawned` being `looks + works` | `ports/slean-lake/src/build/lake_workers.rs` `worker_loop` | `a5860985` |
| `Over`: the end goes by it | `ports/slean-lake/src/build/lake_workers.rs` `wait_for_modules` | `2ed7dda2` |
-/

namespace EndWithoutFreeing

/-- The threads, by what they do, and the queued tasks. -/
structure State where
  queued : Nat
  /-- Those that look at the queue next, or wait there, or free something before they come back to it. -/
  looks : Nat
  /-- Those that run a task. -/
  works : Nat
  /-- Those that have left for good, and free what they hold. -/
  past : Nat

/-- What one of these threads does once the end has begun: none starts any more. -/
inductive Own : State → State → Prop where
  | takes {s} (l : 0 < s.looks) (q : 0 < s.queued) :
      Own s { s with looks := s.looks - 1, works := s.works + 1, queued := s.queued - 1 }
  -- its task has ended, and what waited for that is queued
  | ends {s} (w : 0 < s.works) (kept : Nat) :
      Own s { s with works := s.works - 1, looks := s.looks + 1, queued := s.queued + kept }
  | leaves {s} (l : 0 < s.looks) (q : s.queued = 0) : Own s { s with looks := s.looks - 1, past := s.past + 1 }

/-- What happens: one of them does something, or somebody queues a task. -/
inductive Step : State → State → Prop where
  | own {s s'} (t : Own s s') : Step s s'
  | queue {s} : Step s { s with queued := s.queued + 1 }

inductive Reachable (s₀ : State) : State → Prop where
  | start : Reachable s₀ s₀
  | step {s s'} (h : Reachable s₀ s) (t : Step s s') : Reachable s₀ s'

def State.threads (s : State) : Nat := s.looks + s.works + s.past

theorem threads_stay {s₀ s : State} (h : Reachable s₀ s) : s.threads = s₀.threads := by
  induction h with
  | start => rfl
  | step _ t ih =>
    refine Eq.trans ?_ ih
    cases t with
    | queue => rfl
    | own t => cases t <;> simp only [State.threads] <;> omega

/-- **Theorem.** Once as many are past their work as there are threads, none runs a task, and none is about to take one. -/
theorem nobody_works {s₀ s : State} (h : Reachable s₀ s) (all : s.past = s₀.threads) : s.works = 0 ∧ s.looks = 0 := by
  have := threads_stay h
  simp only [State.threads] at this all
  omega

/-- **Theorem.** When the last one leaves, nothing is queued: whatever was before has been taken, and by `nobody_works` has run. -/
theorem nothing_is_left {s s' : State} {all : Nat} (t : Step s s') (before : s.past ≠ all) (now : s'.past = all) :
    s'.queued = 0 := by
  cases t with
  | queue => exact absurd now before
  | own t =>
    cases t with
    | leaves _ q => exact q
    | _ => exact absurd now before

/-- **Theorem.** As long as one isn't past its work, one has something to do. -/
theorem a_worker_goes_on {s₀ s : State} (h : Reachable s₀ s) (some : s.past ≠ s₀.threads) : ∃ s', Own s s' := by
  have := threads_stay h
  simp only [State.threads] at this some
  by_cases w : 0 < s.works
  · exact ⟨_, .ends w 0⟩
  · by_cases q : 0 < s.queued
    · exact ⟨_, .takes (by omega) q⟩
    · exact ⟨_, .leaves (by omega) (by omega)⟩

/-- What the end of a build goes by: nobody is at work, and nothing is queued or nobody is left. -/
def Over (s : State) : Prop := s.works = 0 ∧ (s.queued = 0 ∨ s.looks = 0)

/-- **Theorem.** Then no module starts, whatever Lake's threads do, unless somebody queues one that one of them takes. -/
theorem no_module_starts {s s' : State} (over : Over s) (t : Own s s') : Over s' := by
  cases t <;> simp only [Over] at over ⊢ <;> omega

/-- **Theorem.** Until then one of them has something to do. -/
theorem a_thread_goes_on {s : State} (more : ¬ Over s) : ∃ s', Own s s' := by
  simp only [Over] at more
  by_cases w : 0 < s.works
  · exact ⟨_, .ends w 0⟩
  · exact ⟨_, .takes (by omega) (by omega)⟩

/-- **Control.** An empty queue isn't enough: a task still runs. -/
theorem bug_an_empty_queue_alone : ∃ s₀ s, Reachable s₀ s ∧ s₀.works = 0 ∧ s.queued = 0 ∧ s.works = 1 :=
  ⟨⟨1, 1, 0, 0⟩, _, .step .start (.own (.takes (by decide) (by decide))), rfl, rfl, rfl⟩

/-- **Control.** Nor may it be asked for where nobody is left: something queued then stays, and nobody has anything to do. -/
theorem bug_nobody_is_left : ∃ s₀ s, Reachable s₀ s ∧ s.queued ≠ 0 ∧ s.works = 0 ∧ ¬ ∃ s', Own s s' := by
  refine ⟨⟨0, 1, 0, 0⟩, _, .step (.step .start (.own (.leaves (by decide) rfl))) .queue, by decide, rfl, ?_⟩
  rintro ⟨_, t⟩
  cases t <;> contradiction

#print axioms nobody_works
#print axioms nothing_is_left
#print axioms a_worker_goes_on
#print axioms no_module_starts
#print axioms a_thread_goes_on
#print axioms bug_an_empty_queue_alone
#print axioms bug_nobody_is_left

end EndWithoutFreeing

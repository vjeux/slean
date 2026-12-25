/-!
# No queued task is left lying (`engines/slean-rt-core/src/task.rs`, spec 010 FR96, FR100)

A queued task wakes a worker only if none looks at the queue next anyway, and a worker rests though something is queued where
enough others are about to look there. This file has these rules as the code has them, for any number of tasks, workers and
seats and any order of their steps, and proves two things:

* Whenever a task is queued and a seat is free, a worker is on its way to the queue (`somebody_comes`): it looks there next,
  and waits for nothing before that but the manager's lock. Once it has that, it waits only if no queued task may run
  (`Step.waits`), or another one that has run a task waits for the lock (`Step.rests`).
* Where a `lean` runs, somebody looks after the queue while anything is in it (`somebody_watches`): there a task runs after some
  time though no seat is free (FR77), and somebody has to look at the clock for that.

## What a step is

The queue, the seats and the workers' counts are read and written with the manager's lock held (T1 in task.rs): what the
code does from taking that lock to giving it back is one step. A standard worker is one of these:

| here | in the code |
|---|---|
| runs a task; `taken` of them have a seat | `State::running`, `seats_taken` |
| `coming` | `State::coming` and `starting_std_workers`: it starts, or was woken and hasn't the lock yet, or looks on for some microseconds (`LOOKS_ON`) |
| `back` | `TaskManager::back`: its task has ended, and it waits for the lock. It counts itself without the lock, right before, and is off the count when it has it |
| `parked` | `State::idle_stack` |
| `looker` | `State::looker`, and whether it was told to look now |
| `sweeping` | idle, without the lock: it gives back what its heap doesn't use, then it looks |

`wake`, `watch`, `seeToTheNext` and `oneMore` are `wake_or_spawn`, `keep_watch`, `see_to_the_next` and `one_more_may_run`.

What a worker hands on at the end of its task isn't in the queue at first: the worker keeps it (`KEPT`), and queues it when it has
the lock again, right before it looks there itself (`HasLock.ends`), or, if it has something else to do first that may take
long, before it does that, as anybody else would (`comes_later`: `Step.queue`, once for each).

Not here: whose turn it is, and whether a seat is kept for a module (`State::first`, `has_seat`, FR77, FR83). A kept seat counts as
taken; who looks after the queue waits no longer than it is kept. A thread that the system refuses (FR91): then those that
have a seat look at the queue when they end. The shutdown, which wakes everybody. And whether what a task does ends.

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `comes` | `engines/slean-rt-core/src/task.rs` `TaskManager::somebody_comes` | `c64ab7fd` |
| `wake` | `engines/slean-rt-core/src/task.rs` `TaskManager::wake_or_spawn` | `515848d5` |
| `wake` | `engines/slean-rt-core/src/task.rs` `TaskManager::wake_one` | `d0fe9514` |
| `watch` | `engines/slean-rt-core/src/task.rs` `TaskManager::keep_watch` | `58021465` |
| `seeToTheNext` | `engines/slean-rt-core/src/task.rs` `TaskManager::see_to_the_next` | `4488d3a4` |
| `oneMore` | `engines/slean-rt-core/src/task.rs` `TaskManager::one_more_may_run` | `9c5d3725` |
| `oneMore`, `Step.queueTold` | `engines/slean-rt-core/src/task.rs` `TaskManager::wake_looker` | `3be13da9` |
| `Step.tells` | `engines/slean-rt-core/src/task.rs` `TaskManager::tell_looker` | `a095ba09` |
| `Step.wakeAll` | `engines/slean-rt-core/src/task.rs` `TaskManager::wake_all` | `52ae9829` |
| `Step.queue`, `queueTold` | `engines/slean-rt-core/src/task.rs` `TaskManager::queue_and_wake` | `795cda6c` |
| `Step.queue`: what was kept | `engines/slean-rt-core/src/task.rs` `TaskManager::comes_later` | `f22e5606` |
| `HasLock.ends`: what is kept | `engines/slean-rt-core/src/task.rs` `TaskManager::start` | `695634e0` |
| `HasLock`, `take`, `waits`, and the steps of a worker | `engines/slean-rt-core/src/task.rs` `TaskManager::worker_main` | `421a0735` |
| `waits`, `HasLock.parked` | `engines/slean-rt-core/src/task.rs` `TaskManager::park_idle` | `e233c267` |
| `HasLock.arrives` | `engines/slean-rt-core/src/task.rs` `Lock::woken` | `87d73cf6` |
| `Step.lean`, `leanTold` | `engines/slean-rt-core/src/task.rs` `keep_or_init_task_manager` | `8d31367e` |
| `Step.gives`, `back`: a task waits for something | `engines/slean-rt-core/src/task.rs` `lending` | `a92a9343` |
| `Step.gives`: a session has ended | `engines/slean-rt-core/src/task.rs` `TaskManager::leave_over` | `0c8a4143` |
| `Step.wakeAll`, `sweepsForAll` | `engines/slean-rt-core/src/task.rs` `collect_all` | `0d8e9bad` |
-/

namespace TaskWakeups

inductive Looker where
  | none | waits | told
deriving DecidableEq

structure State where
  seats : Nat
  /-- Whether a `lean` runs, or has run (`TaskManager::lean_runs`). -/
  lean : Bool
  queued : Nat := 0
  taken : Nat := 0
  coming : Nat := 0
  back : Nat := 0
  parked : Nat := 0
  sweeping : Nat := 0
  looker : Looker := .none

/-- `TaskManager::somebody_comes`: nobody has to be woken. -/
def comes (s : State) : Prop := s.queued = 0 ∨ s.looker = .told ∨ 0 < s.coming + s.back
instance (s : State) : Decidable (comes s) := inferInstanceAs (Decidable (_ ∨ _))

/-- `wake_or_spawn`: the worker that parked last comes, else the one that looks after the queue, else a new one. If all that are
idle sweep, nobody is told. -/
def wake (s : State) : State :=
  if 0 < s.parked then { s with parked := s.parked - 1, coming := s.coming + 1 }
  else match s.looker with
    | .none => if s.sweeping = 0 then { s with coming := s.coming + 1 } else s
    | _ => { s with looker := .told }

/-- `keep_watch`. -/
def watch (s : State) : State :=
  if s.lean = true ∧ ¬ comes s ∧ s.looker = .none ∧ s.sweeping = 0 then wake s else s

/-- `see_to_the_next`. -/
def seeToTheNext (s : State) : State := if ¬ comes s ∧ s.taken < s.seats then wake s else s

/-- `one_more_may_run`. -/
def oneMore (s : State) : State :=
  if comes s ∨ s.taken < s.seats then seeToTheNext s
  else match s.looker with
    | .none => watch s
    | _ => { s with looker := .told }

/-- A worker that runs nothing has the lock now, and is counted nowhere until it goes on: it was on its way, it parked or looked
after the queue and woke up (its time was over, or nothing woke it), it swept, or it's back from a task. That one had a `seat` or
none, and `kept` others, which are queued now. -/
inductive HasLock : State → State → Prop where
  | arrives {s} (h : 0 < s.coming) : HasLock s { s with coming := s.coming - 1 }
  | parked {s} (h : 0 < s.parked) : HasLock s { s with parked := s.parked - 1 }
  | looked {s} : HasLock s { s with looker := .none }
  | swept {s} (h : 0 < s.sweeping) : HasLock s { s with sweeping := s.sweeping - 1 }
  | ends {s} (seat : Bool) (kept : Nat) (b : 0 < s.back) (h : seat = true → 0 < s.taken) :
      HasLock s { s with back := s.back - 1, taken := s.taken - seat.toNat, queued := s.queued + kept }

/-- It takes a task (`State::take`), after which `taken` seats are taken, and sees to the next. -/
def take (s : State) (taken : Nat) : State := watch (seeToTheNext { s with queued := s.queued - 1, taken })

/-- It finds none that may run, and waits: if something is queued and nobody looks after it, that's what it does. -/
def waits (s : State) : State :=
  if s.looker = .none ∧ 0 < s.queued then { s with looker := .waits } else { s with parked := s.parked + 1 }

inductive Step : State → State → Prop where
  -- `queue_and_wake`: a task is queued; whoever looks after the queue is told if it may look too late
  | queue {s} : Step s (watch (seeToTheNext { s with queued := s.queued + 1 }))
  | queueTold {s} (h : s.looker ≠ .none) : Step s { s with queued := s.queued + 1, looker := .told }
  -- `worker_main`: one that has the lock takes a task if one may run. If a seat is free, that's so. If not, the clock may say so
  -- (FR77): the task that has run the longest gives up its seat for it, or it runs without one.
  | takes {s s'} (h : HasLock s s') (q : 0 < s'.queued) (t : Nat) (free : s'.taken < s'.seats → t = s'.taken + 1) :
      Step s (take s' t)
  | waits {s s'} (h : HasLock s s') (no : ¬ (0 < s'.queued ∧ s'.taken < s'.seats)) : Step s (waits s')
  -- its task has ended, and it waits for the lock from now on; where others do, it may rest once it has it (`AT_THE_LOCK`)
  | comesBack {s} : Step s { s with back := s.back + 1 }
  | rests {s s'} (h : HasLock s s') (others : 0 < s'.back) : Step s { s' with parked := s'.parked + 1 }
  -- it looks on for some microseconds; it sweeps; it does so for `collect_all`, which had woken it; its thread ends (FR21)
  | looksOn {s s'} (h : HasLock s s') (e : s'.queued = 0) : Step s { s' with coming := s'.coming + 1 }
  | sweeps {s s'} (h : HasLock s s') : Step s { s' with sweeping := s'.sweeping + 1 }
  | sweepsForAll {s s'} (h : HasLock s s') : Step s (oneMore { s' with sweeping := s'.sweeping + 1 })
  | leaves {s s'} (h : HasLock s s') : Step s (oneMore s')
  -- `wake_all`; the one that looks after the queue is told to look again
  | wakeAll {s} : Step s { s with parked := 0, coming := s.coming + s.parked }
  | tells {s} (h : s.looker ≠ .none) : Step s { s with looker := .told }
  -- `n` tasks give up their seats, to wait for something or since their session ended, which takes `m` queued ones along;
  -- one takes a seat again
  | gives {s} (n m : Nat) : Step s (oneMore { s with taken := s.taken - n, queued := s.queued - m })
  | back {s} : Step s { s with taken := s.taken + 1 }
  -- `keep_or_init_task_manager`: a `lean` runs from now on, in a process that may have tasks already
  | lean {s} (h : s.looker = .none) : Step s (watch { s with lean := true })
  | leanTold {s} (h : s.looker ≠ .none) : Step s { s with lean := true, looker := .told }

inductive Reachable (seats : Nat) (lean : Bool) : State → Prop where
  | init : Reachable seats lean { seats, lean }
  | step {s s'} (h : Reachable seats lean s) (st : Step s s') : Reachable seats lean s'

/-- A worker is on its way to the queue. -/
def OnItsWay (s : State) : Prop := 0 < s.coming + s.back ∨ s.looker = .told ∨ 0 < s.sweeping

/-- If a queued task may run, a worker is on its way. -/
def Looked (s : State) : Prop := 0 < s.queued → s.taken < s.seats → OnItsWay s

/-- Where a `lean` runs, somebody looks after what is queued. -/
def Watched (s : State) : Prop := s.lean = true → 0 < s.queued → OnItsWay s ∨ s.looker = .waits

theorem wake_onItsWay (s : State) : OnItsWay (wake s) := by
  unfold wake OnItsWay
  split
  · exact .inl (by simp only; omega)
  · split
    · split
      · exact .inl (by simp only; omega)
      · rename_i h _; simp [h]; omega
    · simp

theorem comes_onItsWay {s : State} (h : comes s) (q : 0 < s.queued) : OnItsWay s := by
  unfold comes at h; unfold OnItsWay
  rcases h with h | h | h
  · omega
  · exact .inr (.inl h)
  · exact .inl h

theorem wake_queue (s : State) : (wake s).queued = s.queued ∧ (wake s).taken = s.taken ∧ (wake s).seats = s.seats ∧
    (wake s).lean = s.lean := by
  unfold wake; repeat' split
  all_goals simp

/-- After `see_to_the_next` a worker is on its way if a task may run. -/
theorem seeToTheNext_looked (s : State) : Looked (seeToTheNext s) := by
  unfold seeToTheNext; split
  · exact fun _ _ => wake_onItsWay s
  · rename_i h
    intro q t
    exact comes_onItsWay (Classical.byContradiction fun c => h ⟨c, t⟩) q

theorem watch_looked {s : State} (h : Looked s) : Looked (watch s) := by
  unfold watch; split
  · exact fun _ _ => wake_onItsWay s
  · exact h

theorem watch_watched (s : State) : Watched (watch s) := by
  unfold watch; split
  · exact fun _ _ => .inl (wake_onItsWay s)
  · rename_i h
    intro l q
    apply Classical.byContradiction
    intro no
    refine h ⟨l, fun c => no (.inl (comes_onItsWay c q)), ?_, ?_⟩
    · cases e : s.looker with
      | none => rfl
      | waits => exact absurd (.inr e) no
      | told => exact absurd (.inl (.inr (.inl e))) no
    · apply Classical.byContradiction
      intro n
      exact no (.inl (.inr (.inr (Nat.pos_of_ne_zero n))))

theorem oneMore_both (s : State) : Looked (oneMore s) ∧ Watched (oneMore s) := by
  unfold oneMore; split
  · rename_i h
    refine ⟨seeToTheNext_looked s, ?_⟩
    unfold seeToTheNext; split
    · exact fun _ _ => .inl (wake_onItsWay s)
    · rename_i n
      intro _ q
      refine .inl (comes_onItsWay (Classical.byContradiction fun c => ?_) q)
      exact n ⟨c, h.resolve_left c⟩
  · rename_i h
    split
    · exact ⟨watch_looked fun _ t => absurd (.inr t) h, watch_watched s⟩
    · exact ⟨fun _ _ => .inr (.inl rfl), fun _ _ => .inl (.inr (.inl rfl))⟩

theorem inv {seats : Nat} {lean : Bool} {s : State} (h : Reachable seats lean s) : Looked s ∧ Watched s := by
  induction h with
  | init => exact ⟨fun h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  | step _ st ih =>
    have on {s : State} (h : OnItsWay s) : Looked s ∧ Watched s := ⟨fun _ _ => h, fun _ _ => .inl h⟩
    cases st with
    | queue | takes => exact ⟨watch_looked (seeToTheNext_looked _), watch_watched _⟩
    | queueTold | tells | leanTold => exact on (.inr (.inl rfl))
    | @waits s _ no =>
      unfold waits; split
      · exact ⟨fun q t => absurd ⟨q, t⟩ no, fun _ _ => .inr rfl⟩
      · rename_i n
        refine ⟨fun q t => absurd ⟨q, t⟩ no, fun _ q => ?_⟩
        cases e : s.looker with
        | none => exact absurd ⟨e, q⟩ n
        | waits => exact .inr rfl
        | told => exact .inl (.inr (.inl rfl))
    | looksOn => exact on (.inl (by simp only; omega))
    | comesBack => exact on (.inl (Nat.succ_pos _))
    | rests _ b => exact on (.inl (Nat.lt_of_lt_of_le b (Nat.le_add_left _ _)))
    | sweeps => exact on (.inr (.inr (Nat.succ_pos _)))
    | sweepsForAll | leaves | gives => exact oneMore_both _
    | wakeAll =>
      have more {s : State} (h : OnItsWay s) : OnItsWay { s with parked := 0, coming := s.coming + s.parked } := by
        rcases h with h | h | h
        · exact .inl (by simp only; omega)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      exact ⟨fun q t => more (ih.1 q t), fun l q => (ih.2 l q).imp_left more⟩
    | back => exact ⟨fun q t => ih.1 q (Nat.lt_of_succ_lt t), ih.2⟩
    | lean => exact ⟨watch_looked ih.1, watch_watched _⟩

/-- **Theorem.** Whenever a task is queued and a seat is free, a worker is on its way to the queue. -/
theorem somebody_comes {seats : Nat} {lean : Bool} {s : State} (h : Reachable seats lean s) (q : 0 < s.queued)
    (t : s.taken < s.seats) : 0 < s.coming + s.back ∨ s.looker = .told ∨ 0 < s.sweeping :=
  (inv h).1 q t

/-- **Theorem.** Where a `lean` runs, a worker is on its way to the queue or looks after it whenever something is in it. -/
theorem somebody_watches {seats : Nat} {lean : Bool} {s : State} (h : Reachable seats lean s) (q : 0 < s.queued)
    (l : s.lean = true) :
    (0 < s.coming + s.back ∨ s.looker = .told ∨ 0 < s.sweeping) ∨ s.looker = .waits :=
  (inv h).2 l q

/-- **Control.** If a worker whose thread ends for its small stack didn't see to the queue (`one_more_may_run`), what it has just
queued would be left lying: a seat is free, and nobody looks. -/
theorem bug_one_that_ends_sees_to_nobody :
    ∃ s s', Reachable 2 false s ∧ HasLock s s' ∧ ¬ Looked s' := by
  have h : Reachable 2 false _ := .init
  have h := h.step .queue
  have h := h.step (.takes (.arrives (by decide)) (by decide) 1 (by decide))
  have h := h.step .comesBack
  exact ⟨_, _, h, .ends true 1 (by decide) (by decide), fun l => absurd (l (by decide) (by decide)) (by unfold OnItsWay; decide)⟩

/-- **Control.** Without `see_to_the_next`, one that takes a task leaves another one lying: whoever queued that had woken nobody,
since this one was on its way. -/
theorem bug_one_that_takes_a_task_sees_to_no_other :
    ∃ s s', Reachable 2 false s ∧ HasLock s s' ∧ ¬ Looked { s' with queued := s'.queued - 1, taken := s'.taken + 1 } := by
  have h : Reachable 2 false _ := .init
  have h := h.step .queue
  have h := h.step .queue
  exact ⟨_, _, h, .arrives (by decide), fun l => absurd (l (by decide) (by decide)) (by unfold OnItsWay; decide)⟩

/-- **Control.** If a worker that finds four others at the lock were to rest though those only run on their way to it, not counted
yet or any more, a task would be left lying: whoever rests asks the count with the lock held (`rests`'s `others`). -/
theorem bug_one_rests_and_nobody_comes :
    ∃ s s', Reachable 2 false s ∧ HasLock s s' ∧ ¬ Looked { s' with parked := s'.parked + 1 } := by
  have h : Reachable 2 false _ := .init
  have h := h.step .queue
  exact ⟨_, _, h, .arrives (by decide), fun l => absurd (l (by decide) (by decide)) (by unfold OnItsWay; decide)⟩

#print axioms somebody_comes
#print axioms somebody_watches
#print axioms bug_one_that_ends_sees_to_nobody
#print axioms bug_one_that_takes_a_task_sees_to_no_other
#print axioms bug_one_rests_and_nobody_comes

end TaskWakeups

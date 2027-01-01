/-!
# Whoever asks is told once nobody goes on (`engines/slean-rt-core/src/task_queue.rs`, `task.rs`, `mutex.rs`, spec 010 FR128)

A thread waits for a task, and wants to be told as soon as no task of its session goes on that could end it: each has ended, or sleeps until another one wakes it. Nobody looks from time to time. Whoever comes
to rest looks whether he was the last, if anybody asks; and whoever asks says so and looks himself.

How many go on is no number that's kept: it's added up from seven that many threads change, and read one after the other (`Queue::goes_by`). So what's added up may never have been so at any one moment. What's to
be shown, for any number of tasks and whatever each of them does between two of these reads:

* **nobody is told too early** (`nobody_is_missed`): where the sum is 0, there was a moment among the reads at which nobody went on;
* **nobody waits for ever** (`who_asks_is_told`): once nobody goes on and nobody will, whoever asks is told: by the one who came to rest last, or by himself;
* **nobody misses the next time** (`who_asks_for_the_next_is_told`): whoever was told, and only wants to hear of what comes after that, is told once one more has come to rest and nobody goes on.

**What a task counts for** is in `Kind`: whether it's queued or has a place (`place`), whether it was told to go on without one and hasn't said that it's through with that (`told`), and whether it sleeps and
nobody has woken it (`asleep`; one less than nothing where that was said first), and whether it has said that it asks in vain (`inVain`). Each step changes one of the four, as in the code each is an addition to one number. Two things are asked of each caller: *whoever has
another one go on says so before he's counted out himself*, and *whoever comes to rest looks after that*. The first one is that a task which goes on counts for something in every kind there is (`goes_on_counts`),
the second one is `Step.rests`.

| here | in the code |
|---|---|
| `Kind.on` | it's queued, or a worker runs it |
| `Kind.away` | it has ended, or there's none yet, or it waits for another one and has given up its place |
| `Kind.told` | it was told that it may go on, and has no place yet; or it does without: it has a thread of its own, or waits for something outside (`blocking`) |
| `Kind.back` | it has its place again, and hasn't said that it's no longer without |
| `Kind.leaves` | it has said that it goes on without a place, and has it still (`blocking` begins) |
| `Kind.rests`, `Kind.restsApart` | it sleeps in `IO.waitAny`, a lock or a `Condvar`, with its place, or without one |
| `Kind.early`, `Kind.earlyApart` | the same, but whoever wakes it was there first: it doesn't sleep yet |
| `Kind.vain`, `Kind.vainApart` | it sleeps for a time or computes, with its place or without one, and has said that it asks in vain for what another one is to do (`asks_in_vain`) |
| `Kind.late` | the system refused it a thread, so it was queued, and it's over: whoever has queued it has yet to say so |

A thread that asks counts as a task of its own once it's told (`away` before, `told` then), whatever it is beside that.

**Taken as given:** whoever has something to do gets to it; each read and each change is `SeqCst`, so they all have one order.

**Not here:** what a thread does that is no task's, and what the event loop will bring: neither counts, so somebody may be told although one of these would end the task. Whoever asks has to be right with that. Nor a session that has ended (`Queue::leaves`): from then on whoever
asks is told at once.

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `Reads`, `Reads.sum` | `engines/slean-rt-core/src/task_queue.rs` `Queue::goes_by` | `acc4f8c5` |
| `Reads.place`: one read, or with the queue's lock | `engines/slean-rt-core/src/task_queue.rs` `Queue::busy` | `ca52e774` |
| `Look`; who is told: all that are on the list, and of those who ask for the next time the ones of whom `who_asks_for_the_next_is_told` speaks | `engines/slean-rt-core/src/task_queue.rs` `Queue::looks` | `267d398f` |
| `who_asks_is_told`: he's counted, then he looks; `before` | `engines/slean-rt-core/src/task_queue.rs` `Queue::asks` | `b21e0ba0` |
| `Step.goes`: `away` to `told`, `on` to `leaves` | `engines/slean-rt-core/src/task_queue.rs` `Queue::goes_on` | `a2c32b55` |
| `back` to `on` | `engines/slean-rt-core/src/task_queue.rs` `Queue::has_gone_on` | `f8528ce6` |
| `told` to `away`, `late` to `away`; `back` to `on`, where that one hasn't ended yet | `engines/slean-rt-core/src/task_queue.rs` `Queue::is_through` | `b8cc709b` |
| `on` to `vain`, `told` to `vainApart` | `engines/slean-rt-core/src/task_queue.rs` `Queue::asks_in_vain` | `5bd51871` |
| `vain` to `on`, `vainApart` to `told` | `engines/slean-rt-core/src/task_queue.rs` `Queue::has_an_answer` | `767f9c3d` |
| `said`: after he was counted out, and before he looks | `engines/slean-rt-core/src/task_queue.rs` `Queue::has_come_to_rest` | `d03a4aca` |
| `counted`, from before the first time he asks until he's through with all | `engines/slean-rt-core/src/task_queue.rs` `Queue::counts_rests` | `b498fff6` |
| the same, which each task says for itself: it has an answer before it ends (`ends`), before it waits in another way (`givesItUp`, `sleeps`), and before it goes on without its place (`goesWithout`) | `engines/slean-rt-core/src/task.rs` `asks_in_vain` | `64028e96` |
| the other way; so `vain` leads to `on` alone, and `vainApart` to `told` | `engines/slean-rt-core/src/task.rs` `has_an_answer` | `bc8b9e7f` |
| a task's end takes back what it has said, before that's counted; and so does leaving the evaluation in which one runs | `engines/slean-rt-core/src/task.rs` `TaskManager::run_one` | `0f9f30e5` |
| `on` to `rests`, `told` to `restsApart`; `early` to `on`, `earlyApart` to `told` | `engines/slean-rt-core/src/task_queue.rs` `Queue::rests` | `9e05d2dd` |
| `rests` to `on`, `restsApart` to `told`; `on` to `early`, `told` to `earlyApart` | `engines/slean-rt-core/src/task_queue.rs` `Queue::wakes` | `621f69a9` |
| the same, said once for each sleep | `engines/slean-rt-core/src/task.rs` `Waiter::is_told` | `66c5dc04` |
| that he sleeps, said once as well, whether he was woken by then or not | `engines/slean-rt-core/src/task.rs` `Waiter::falls_asleep` | `b7d8b4b0` |
| whose task it is: a worker's, or the one that the thread was made for | `engines/slean-rt-core/src/task.rs` `Waiter::here` | `b58348c2` |
| `on` to `away`; `leaves` to `told` | `engines/slean-rt-core/src/task_queue.rs` `Queue::begins_to_wait` | `b8393981` |
| `told` to `back`; `away` to `on`, of one who waited for a task and is told himself that nobody goes on | `engines/slean-rt-core/src/task_queue.rs` `Queue::wait_is_over` | `18df3720` |
| `on` to `away`: a task has ended, and what that sets free is queued in the same step, or told before it | `engines/slean-rt-core/src/task.rs` `TaskManager::ends_a_task` | `18556dbf` |
| `away` to `told`, before whoever sets it free is counted out: it gets a thread of its own | `engines/slean-rt-core/src/task.rs` `TaskManager::hands_on` | `efda36cb` |
| `told` to `away`: that thread is through | `engines/slean-rt-core/src/task.rs` `TaskManager::spawn_dedicated_worker` | `235a8ede` |
| `told` to `back`, `back` to `late`: the system gives none | `engines/slean-rt-core/src/task.rs` `TaskManager::after_that` | `e734f6df` |
| `on` to `leaves`, `leaves` to `told`, `told` to `back`, `back` to `on` | `engines/slean-rt-core/src/task.rs` `lending` | `720e9f9f` |
| `on` to `away`, `told` to `back`, `back` to `on`, with a place; the sleeps without one | `engines/slean-rt-core/src/task.rs` `TaskManager::wait_for` | `21c4a55b` |
| whoever ends a task says to those who wait for it that they go on before that's counted out | `engines/slean-rt-core/src/task.rs` `TaskManager::step` | `c68deda8` |
| `on` to `away`: one that's dead leaves the queue | `engines/slean-rt-core/src/task.rs` `TaskManager::deactivate_task` | `f1dd7fbf` |
| `on` to `rests`, or `early` first: each of the tasks may wake it | `engines/slean-rt-core/src/task.rs` `TaskManager::wait_any` | `09293c68` |
| the same for a lock | `engines/slean-rt-core/src/mutex.rs` `Parking::wait_until` | `92058842` |
| the same for a notification | `engines/slean-rt-core/src/mutex.rs` `lean_io_condvar_wait` | `2ace5c2a` |
-/

namespace NobodyGoesOn

/-- What a task is at, for who counts. -/
inductive Kind where
  | away | on | told | back | leaves | rests | restsApart | early | earlyApart | late | vain | vainApart
deriving DecidableEq

namespace Kind

/-- It's queued or has a place (`Queue::counted`). -/
def place : Kind → Int
  | on | back | leaves | rests | early | vain => 1
  | _ => 0

/-- It was told to go on without one, and hasn't said that it's through with that (`Moves::told` less `went_on`). -/
def without : Kind → Int
  | told | back | leaves | restsApart | earlyApart | late | vainApart => 1
  | _ => 0

/-- It sleeps, and nobody has woken it (`Moves::fell` less `woke`). -/
def asleep : Kind → Int
  | rests | restsApart => 1
  | early | earlyApart => -1
  | _ => 0

/-- It has said that it asks in vain, and not yet that it has an answer (`Moves::in_vain` less `answered`). -/
def inVain : Kind → Int
  | vain | vainApart => 1
  | _ => 0

/-- What's added up for it. -/
def counts (k : Kind) : Int := k.place + k.without - k.asleep - k.inVain

/-- Somebody has yet to do something for it, and waits for nobody with that, for all that's known. -/
def goesOn : Kind → Bool
  | away | rests | restsApart | vain | vainApart => false
  | _ => true

theorem counts_nonneg (k : Kind) : 0 ≤ k.counts := by cases k <;> decide

/-- **Whoever goes on counts, whatever he's at, and nobody else does.** -/
theorem goes_on_counts (k : Kind) : k.goesOn = true ↔ 0 < k.counts := by cases k <;> decide

end Kind

/-- The six numbers that only grow, and the tasks: as many as there'll ever be. -/
structure State where
  tasks : List Kind
  told : Int := 0
  wentOn : Int := 0
  fell : Int := 0
  woke : Int := 0
  inVain : Int := 0
  answered : Int := 0

def total (f : Kind → Int) (l : List Kind) : Int := (l.map f).sum

theorem total_set (f : Kind → Int) : ∀ (l : List Kind) (i : Nat) (h : i < l.length) (k : Kind), total f (l.set i k) = total f l - f l[i] + f k
  | [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _, k => by simp only [total, List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | a :: l, i + 1, h, k => by
    have := total_set f l i (Nat.lt_of_succ_lt_succ h) k
    simp only [total, List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ] at this ⊢; omega

theorem total_counts (l : List Kind) : total Kind.counts l = total Kind.place l + total Kind.without l - total Kind.asleep l - total Kind.inVain l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, List.map_cons, List.sum_cons, Kind.counts] at ih ⊢; omega

theorem total_nonneg (l : List Kind) : 0 ≤ total Kind.counts l := by
  induction l with
  | nil => decide
  | cons a l ih => have := a.counts_nonneg; simp only [total, List.map_cons, List.sum_cons] at ih ⊢; omega

namespace State

/-- How many are queued or have a place. -/
def place (s : State) : Int := total Kind.place s.tasks

/-- What the numbers come to at one moment. -/
def sum (s : State) : Int := s.place + (s.told - s.wentOn) - (s.fell - s.woke) - (s.inVain - s.answered)

def somebodyGoesOn (s : State) : Prop := ∃ k ∈ s.tasks, k.goesOn = true

/-- The numbers are what the tasks count for. -/
structure Right (s : State) : Prop where
  without : s.told - s.wentOn = total Kind.without s.tasks
  asleep : s.fell - s.woke = total Kind.asleep s.tasks
  inVain : s.inVain - s.answered = total Kind.inVain s.tasks

theorem Right.sum_eq {s : State} (h : s.Right) : s.sum = total Kind.counts s.tasks := by
  have := total_counts s.tasks; have := h.without; have := h.asleep; have := h.inVain
  simp only [sum, place]; omega

/-- **At any one moment the sum is 0 exactly if nobody goes on.** -/
theorem Right.sum_is_zero {s : State} (h : s.Right) : s.sum = 0 ↔ ¬ s.somebodyGoesOn := by
  rw [h.sum_eq]; unfold somebodyGoesOn
  induction s.tasks with
  | nil => simp [total]
  | cons a l ih =>
    have ha := a.counts_nonneg; have hl := total_nonneg l; have hg := a.goes_on_counts
    have e : total Kind.counts (a :: l) = a.counts + total Kind.counts l := by simp [total]
    rw [e]
    constructor
    · intro h0 ⟨k, hk, hon⟩
      cases hk with
      | head => have := hg.1 hon; omega
      | tail _ hk => exact ih.1 (by omega) ⟨k, hk, hon⟩
    · intro hn
      have h1 : ¬ 0 < a.counts := fun h => hn ⟨a, .head _, hg.2 h⟩
      have h2 := ih.2 fun ⟨k, hk, hon⟩ => hn ⟨k, .tail _ hk, hon⟩
      omega

end State

/-- What a step of one task does, from one kind to another: how it changes the six numbers. (One of them, or none and the tasks' places.) -/
inductive Move : Kind → Kind → (told wentOn fell woke inVain answered : Int) → Prop where
  -- the queue's number
  | queued : Move .away .on 0 0 0 0 0 0
  | ends : Move .on .away 0 0 0 0 0 0
  | hasItsPlace : Move .told .back 0 0 0 0 0 0
  | givesItUp : Move .leaves .told 0 0 0 0 0 0
  | endsLate : Move .back .late 0 0 0 0 0 0
  -- `goes_on`
  | isTold : Move .away .told 1 0 0 0 0 0
  | goesWithout : Move .on .leaves 1 0 0 0 0 0
  -- `has_gone_on`, `is_through`
  | hasGoneOn : Move .back .on 0 1 0 0 0 0
  | isThrough : Move .told .away 0 1 0 0 0 0
  | isThroughLate : Move .late .away 0 1 0 0 0 0
  -- `rests`
  | sleeps : Move .on .rests 0 0 1 0 0 0
  | sleepsApart : Move .told .restsApart 0 0 1 0 0 0
  | isAwake : Move .early .on 0 0 1 0 0 0
  | isAwakeApart : Move .earlyApart .told 0 0 1 0 0 0
  -- `wakes`
  | wakes : Move .rests .on 0 0 0 1 0 0
  | wakesApart : Move .restsApart .told 0 0 0 1 0 0
  | wakesEarly : Move .on .early 0 0 0 1 0 0
  | wakesEarlyApart : Move .told .earlyApart 0 0 0 1 0 0
  -- `asks_in_vain`, `has_an_answer`
  | asksInVain : Move .on .vain 0 0 0 0 1 0
  | asksInVainApart : Move .told .vainApart 0 0 0 0 1 0
  | hasAnAnswer : Move .vain .on 0 0 0 0 0 1
  | hasAnAnswerApart : Move .vainApart .told 0 0 0 0 0 1

/-- One step of all: a task's, or one that changes nothing here (a read). -/
inductive Step : State → State → Prop where
  | nothing (s : State) : Step s s
  | goes (s : State) (i : Nat) (h : i < s.tasks.length) (k : Kind) {a b c d e f : Int} (m : Move s.tasks[i] k a b c d e f) :
    Step s { tasks := s.tasks.set i k, told := s.told + a, wentOn := s.wentOn + b, fell := s.fell + c, woke := s.woke + d, inVain := s.inVain + e, answered := s.answered + f }

theorem Move.numbers {j k : Kind} {a b c d e f : Int} (m : Move j k a b c d e f) :
    a - b = k.without - j.without ∧ c - d = k.asleep - j.asleep ∧ e - f = k.inVain - j.inVain ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f := by
  cases m <;> decide

theorem Step.right {s t : State} (h : Step s t) (r : s.Right) : t.Right := by
  cases h with
  | nothing => exact r
  | goes i hi k m =>
    obtain ⟨h1, h2, h3, -⟩ := m.numbers
    have := r.without; have := r.asleep; have := r.inVain
    constructor <;> simp only [total_set _ _ _ hi] <;> omega

/-- None of the six numbers is less than it was. -/
structure State.Upto (s t : State) : Prop where
  told : s.told ≤ t.told
  wentOn : s.wentOn ≤ t.wentOn
  fell : s.fell ≤ t.fell
  woke : s.woke ≤ t.woke
  inVain : s.inVain ≤ t.inVain
  answered : s.answered ≤ t.answered

theorem Step.grows {s t : State} (h : Step s t) : s.Upto t := by
  cases h with
  | nothing => constructor <;> exact Int.le_refl _
  | goes i hi k m => obtain ⟨-, -, -, _, _, _, _, _, _⟩ := m.numbers; constructor <;> simp only <;> omega

/-- All that happens, one step after the other. -/
structure Run where
  at_ : Nat → State
  begins : (at_ 0).Right
  step : ∀ k, Step (at_ k) (at_ (k + 1))

namespace Run
variable (r : Run)

theorem right (k : Nat) : (r.at_ k).Right := by
  induction k with
  | zero => exact r.begins
  | succ k ih => exact (r.step k).right ih

theorem grows {j k : Nat} (h : j ≤ k) : (r.at_ j).Upto (r.at_ k) := by
  induction h with
  | refl => constructor <;> exact Int.le_refl _
  | @step m _ ih =>
    have g := (r.step m).grows
    exact ⟨Int.le_trans ih.told g.told, Int.le_trans ih.wentOn g.wentOn, Int.le_trans ih.fell g.fell, Int.le_trans ih.woke g.woke, Int.le_trans ih.inVain g.inVain, Int.le_trans ih.answered g.answered⟩

end Run

/-- When `goes_by` reads what: twice the three numbers that say that somebody goes on, first and last. -/
structure Reads where
  (told woke answered wentOn fell inVain place told' woke' answered' : Nat)
  h1 : told ≤ woke
  h2 : woke ≤ answered
  h3 : answered ≤ wentOn
  h4 : wentOn ≤ fell
  h5 : fell ≤ inVain
  h6 : inVain ≤ place
  h7 : place ≤ told'
  h8 : told' ≤ woke'
  h9 : woke' ≤ answered'

namespace Reads
variable (r : Run) (d : Reads)

theorem order : d.told ≤ d.woke ∧ d.woke ≤ d.answered ∧ d.answered ≤ d.wentOn ∧ d.wentOn ≤ d.fell ∧ d.fell ≤ d.inVain ∧ d.inVain ≤ d.place ∧ d.place ≤ d.told' ∧ d.told' ≤ d.woke' ∧ d.woke' ≤ d.answered' :=
  ⟨d.h1, d.h2, d.h3, d.h4, d.h5, d.h6, d.h7, d.h8, d.h9⟩

/-- It has read the same both times, and doesn't begin again. -/
def isThrough : Prop :=
  (r.at_ d.told').told = (r.at_ d.told).told ∧ (r.at_ d.woke').woke = (r.at_ d.woke).woke ∧ (r.at_ d.answered').answered = (r.at_ d.answered).answered

/-- What it adds up. -/
def sum : Int :=
  (r.at_ d.place).place + ((r.at_ d.told).told - (r.at_ d.wentOn).wentOn) - ((r.at_ d.fell).fell - (r.at_ d.woke).woke) - ((r.at_ d.inVain).inVain - (r.at_ d.answered).answered)

/-- It's never less than what it was as it read the places. -/
theorem at_least (h : d.isThrough r) : (r.at_ d.place).sum ≤ d.sum r := by
  have o := d.order
  have t1 := (r.grows (j := d.told) (k := d.place) (by omega)).told
  have t2 := (r.grows (j := d.place) (k := d.told') (by omega)).told
  have w1 := (r.grows (j := d.woke) (k := d.place) (by omega)).woke
  have w2 := (r.grows (j := d.place) (k := d.woke') (by omega)).woke
  have a1 := (r.grows (j := d.answered) (k := d.place) (by omega)).answered
  have a2 := (r.grows (j := d.place) (k := d.answered') (by omega)).answered
  have g := (r.grows (j := d.wentOn) (k := d.place) (by omega)).wentOn
  have f := (r.grows (j := d.fell) (k := d.place) (by omega)).fell
  have v := (r.grows (j := d.inVain) (k := d.place) (by omega)).inVain
  obtain ⟨e1, e2, e3⟩ := h
  simp only [sum, State.sum]; omega

/-- **Nobody is missed:** where it adds up to nothing, nobody went on as it read the places. (That's after it began: so whoever had asked by then is told of a moment after that.) -/
theorem nobody_is_missed (h : d.isThrough r) (h0 : d.sum r ≤ 0) : ¬ (r.at_ d.place).somebodyGoesOn := by
  have := d.at_least r h
  have := total_nonneg (r.at_ d.place).tasks
  have := (r.right d.place).sum_eq
  exact (r.right d.place).sum_is_zero.1 (by omega)

end Reads

/-- While nobody goes on, and as long as nobody does again, the numbers stay as they are. -/
theorem Run.stays (r : Run) {j : Nat} (h : ∀ k, j ≤ k → ¬ (r.at_ k).somebodyGoesOn) {k : Nat} (hk : j ≤ k) : r.at_ k = r.at_ j := by
  induction hk with
  | refl => rfl
  | step hk ih =>
    rename_i k
    rw [← ih]
    have h0 := h k hk; have h1 := h (k + 1) (by exact Nat.le_succ_of_le hk)
    revert h1; have := r.step k; revert this
    generalize r.at_ (k + 1) = t; intro st
    cases st with
    | nothing => intro _; rfl
    | goes i hi x m =>
      intro h1; exfalso
      -- a task that goes from one kind to another goes on before that or after it
      have hb : (r.at_ k).tasks[i].goesOn = false := by
        cases e : (r.at_ k).tasks[i].goesOn with
        | false => rfl
        | true => exact absurd ⟨_, List.getElem_mem hi, e⟩ h0
      have ha : x.goesOn = false := by
        cases e : x.goesOn with
        | false => rfl
        | true => exact absurd ⟨x, List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩, e⟩ h1
      revert ha hb; generalize (r.at_ k).tasks[i] = y at m; cases m <;> decide

/-- `looks`: whether anybody asks is read at `asked`; then the numbers; and with the lock of those who ask how many have come to rest, at `rests`, and the numbers once more. -/
structure Look where
  asked : Nat
  first : Reads
  rests : Nat
  again : Reads
  h1 : asked ≤ first.told
  h2 : first.answered' ≤ rests
  h3 : rests ≤ again.told

/-- It comes to nothing both times: then it tells all who are on the list. -/
def Look.tells (r : Run) (l : Look) : Prop := (l.first.isThrough r ∧ l.first.sum r ≤ 0) ∧ l.again.isThrough r ∧ l.again.sum r ≤ 0

/-- Whoever looks once nobody goes on any more finds that. -/
theorem Look.finds (r : Run) (l : Look) {j : Nat} (h : ∀ k, j ≤ k → ¬ (r.at_ k).somebodyGoesOn) (hj : j ≤ l.asked) : l.tells r := by
  have one : ∀ d : Reads, j ≤ d.told → d.isThrough r ∧ d.sum r ≤ 0 := by
    intro d hd
    have e : ∀ k, d.told ≤ k → r.at_ k = r.at_ j := fun k hk => r.stays h (by omega)
    have o := d.order
    have z := (r.right j).sum_is_zero.2 (h j (Nat.le_refl _))
    unfold Reads.isThrough Reads.sum
    rw [e d.told (by omega), e d.woke (by omega), e d.answered (by omega), e d.wentOn (by omega), e d.fell (by omega), e d.inVain (by omega), e d.place (by omega), e d.told' (by omega), e d.woke' (by omega), e d.answered' (by omega)]
    simp only [State.sum] at z
    exact ⟨⟨rfl, rfl, rfl⟩, by omega⟩
  have := l.h1; have := l.h2; have := l.h3; have := l.first.order
  exact ⟨one _ (by omega), one _ (by omega)⟩

/-- **Whoever asks is told.** From `j` on nobody goes on, by a step that the last one to come to rest took right before; `last` is his look, which comes after that step. Somebody is on the list and counted since `counted`, and looks
himself after that, by `own`. Then one of the two looks finds that nobody goes on, and finds him: the last one's, if he was counted by then, or else his own. -/
theorem who_asks_is_told (r : Run) {j counted : Nat} (h : ∀ k, j ≤ k → ¬ (r.at_ k).somebodyGoesOn)
    (last : Look) (h1 : j ≤ last.asked) (own : Look) (h2 : counted ≤ own.asked) :
    (counted ≤ last.asked ∧ last.tells r) ∨ (counted ≤ own.asked ∧ own.tells r) := by
  by_cases e : counted ≤ last.asked
  · exact .inl ⟨e, last.finds r h h1⟩
  · exact .inr ⟨h2, own.finds r h (by omega)⟩

/-- **Whoever was told, and wants to hear of what comes after that alone, is told of it.** `count` says how many have come to rest (`Askers::rests`), which each says after he's counted out and before he looks: the last one at `said`. The look
by which somebody was told had read that number at `before`, and he asks for one more than that. If the last one said it after that, he's told as above, and the look that finds him has read a greater number. (Else the one that he was told of is
this very time.) -/
theorem who_asks_for_the_next_is_told (r : Run) (count : Nat → Nat) (grows : ∀ {j k}, j ≤ k → count j ≤ count k) {j said before counted : Nat}
    (h : ∀ k, j ≤ k → ¬ (r.at_ k).somebodyGoesOn) (hs : j ≤ said) (one : count said < count (said + 1)) (hb : before ≤ said)
    (last : Look) (h1 : said + 1 ≤ last.asked) (own : Look) (h2 : counted ≤ own.asked) :
    (counted ≤ last.asked ∧ last.tells r ∧ count before < count last.rests) ∨ (counted ≤ own.asked ∧ own.tells r ∧ count before < count own.rests) := by
  have more : ∀ l : Look, said + 1 ≤ l.asked → count before < count l.rests := by
    intro l hl
    have := l.h1; have := l.h2; have := l.first.order
    exact Nat.lt_of_le_of_lt (grows hb) (Nat.lt_of_lt_of_le one (grows (by omega)))
  rcases who_asks_is_told r h last (by omega) own h2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, b, more last h1⟩
  · by_cases e : counted ≤ last.asked
    · exact .inl ⟨e, last.finds r h (by omega), more last h1⟩
    · exact .inr ⟨a, b, more own (by omega)⟩

/-- Each step after which its task doesn't go on is one that ends in a look (`ends_a_task`, `begins_to_wait`, `rests`, `is_through`, `asks_in_vain`, and `deactivate_task` for a dead one): there are no others. -/
theorem who_comes_to_rest {j k : Kind} {a b c d e f : Int} (m : Move j k a b c d e f) (h : k.goesOn = false) :
    (j = .on ∧ k = .away) ∨ (j = .told ∧ k = .away) ∨ (j = .late ∧ k = .away) ∨ (j = .on ∧ k = .rests) ∨ (j = .told ∧ k = .restsApart) ∨
      (j = .on ∧ k = .vain) ∨ (j = .told ∧ k = .vainApart) := by
  cases m <;> revert h <;> decide

/-!
## What it needs

Each of these is a way in which the code could have been, or was for some hours, and what comes of it.
-/

/-- The tasks of a run in which one is told to go on by another one, which is over right after that. -/
def Bug.at_ : Nat → State
  | 0 => { tasks := [.on, .away] }
  | 1 => { tasks := [.on, .told], told := 1 }
  | _ + 2 => { tasks := [.away, .told], told := 1 }

def Bug.run : Run where
  at_ := Bug.at_
  begins := ⟨rfl, rfl, rfl⟩
  step
    | 0 => .goes (Bug.at_ 0) 1 (by decide) .told .isTold
    | 1 => .goes (Bug.at_ 1) 0 (by decide) .away .ends
    | _ + 2 => .nothing _

/-- A second read of `told`, `woke` and `answered` is needed: here the sum is 0 though one goes on all the time. -/
theorem bug_one_read_is_not_enough : ∃ (r : Run) (d : Reads), d.sum r = 0 ∧ ∀ k, (r.at_ k).somebodyGoesOn := by
  refine ⟨Bug.run, ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by decide, ?_⟩
  intro k
  match k with
  | 0 => exact ⟨.on, .head _, rfl⟩
  | 1 => exact ⟨.on, .head _, rfl⟩
  | _ + 2 => exact ⟨.told, .tail _ (.head _), rfl⟩

/-- A task that the system refused a thread was queued, and is over before whoever has queued it says so. As its own worker looks, it counts still: so whoever says so later has to look as well (`is_through`). -/
theorem bug_who_says_it_late_has_to_look : ∃ s t : State, Step s t ∧ s.Right ∧ t.Right ∧ s.sum = 1 ∧ ¬ t.somebodyGoesOn := by
  refine ⟨{ tasks := [.late], told := 1 }, _, .goes _ 0 (by decide) .away .isThroughLate, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, ?_⟩
  rintro ⟨k, hk, h⟩
  simp only [List.set_cons_zero, List.mem_singleton] at hk; subst hk; cases h

#print axioms Reads.nobody_is_missed
#print axioms who_asks_is_told
#print axioms who_asks_for_the_next_is_told
#print axioms who_comes_to_rest
end NobodyGoesOn

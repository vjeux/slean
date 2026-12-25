/-!
# The event loop waits without its lock, and comes too late to nothing (`engines/slean-rt-core/src/uv/`, spec 010 FR97)

One thread runs the event loop: it calls back what is due, then waits until something happens. In Lean's runtime it keeps the
loop's lock for the wait, so that whoever wants to start a read or a timer has to interrupt it. Here it gives the lock back
first (`run` in event_loop.rs). What another thread changes meanwhile, with the lock held, is of two kinds:

* The system sees it: a descriptor that is watched from now on, or not any more (`epoll_ctl`, `kevent`). There's nothing to do.
* The loop has to look at it: a timer, something pending, a handle to close, and what the wait was given when it began
  (`Loop::changed`). The thread that changed it wakes the loop as it gives the lock back, but only if the wait would last too long
  otherwise (`Loop::wake`).

This file proves that this is enough, for any number of threads and changes and any times: while the loop waits, it's being
woken, or there's nothing to do and no timer is due before the wait ends (`comes_in_time`), but for what passed between the loop's
asking the clock and the wait's beginning, in which its thread only gives the lock back (`late_by_no_more`).

| here | in the code |
|---|---|
| `now` | the clock (`now_ms`) |
| `wait` | the loop's thread waits, or gives the lock back to do so: when it asked the clock (`before_wait`), and how long the system's wait may last (`Wait::timeout`): 0 for not at all, `none` for until something happens |
| `began` | when the system's wait began, if it did |
| `told` | `Loop::waits_until`: until when the other threads believe that the wait lasts; 0 once one of them wakes the loop |
| `woken` | the waker has been written to, or the thread that wakes the loop is about to (`async_send_fd`, right after it gave the lock back) |
| `timers` | when each timer is due (`Loop::timers`) |
| `work` | something is pending, or a handle is to be closed (`Loop::pending`, `closing`) |
| `changed` | `Loop::changed` |

A step is what one thread does with the lock held, or the system's wait beginning, or time passing. Times are the loop's; 0 is "at
once", and `none` for a time is "never" (`u64::MAX`).

Not here: that the system's wait ends when it was told to and as soon as the waker was written to.
-/

namespace EventLoopWait

/-- `t` comes before the time `u`; the time `none` never comes. -/
def Before (t : Nat) : Option Nat → Prop
  | none => True
  | some u => t < u

structure Wait where
  asked : Nat
  lasts : Option Nat

/-- Until when it lasts, reckoned from when the clock was asked. -/
def Wait.until (w : Wait) : Option Nat :=
  match w.lasts with
  | some 0 => some 0
  | some l => some (w.asked + l)
  | none => none

structure State where
  now : Nat := 0
  timers : List Nat := []
  work : Bool := false
  changed : Bool := false
  wait : Option Wait := none
  began : Option Nat := none
  told : Option (Option Nat) := none
  woken : Bool := false

/-- Something is due before the time `u` (`Loop::wake`'s `next < until`). -/
def DueBefore (s : State) (u : Option Nat) : Prop :=
  ((s.work = true ∨ s.changed = true) ∧ Before 0 u) ∨ ∃ t, t ∈ s.timers ∧ Before t u

/-- A thread that isn't the loop's changed `s`, and gives the lock back (`unlock`). -/
inductive Unlocks (s : State) : State → Prop where
  | wakes {u} (h : s.told = some u) (due : DueBefore s u) : Unlocks s { s with told := some (some 0), woken := true }
  | leaves (h : ∀ u, s.told = some u → ¬ DueBefore s u) : Unlocks s s

inductive Step : State → State → Prop where
  | passes {s} (n : Nat) : Step s { s with now := s.now + n }
  -- another thread starts and stops timers, has something pending, closes a handle, or changes what the wait was given
  | other {s s'} (timers : List Nat) (work changed : Bool) (h : Unlocks { s with timers, work, changed } s') : Step s s'
  -- `before_wait`: what was pending is called back, then the clock is asked. The wait doesn't last at all while there's
  -- something to do, and no longer than until the first timer is due (`backend_timeout`, `next_timeout`).
  | asks {s} (timers : List Nat) (work : Bool) (l : Option Nat) (h : s.wait = none)
      (due : l = some 0 ∨ (work = false ∧ ∀ t, t ∈ timers → ¬ Before t (Wait.until ⟨s.now, l⟩))) :
      Step s { s with
        timers, work, changed := false, wait := some ⟨s.now, l⟩, began := none, told := some (Wait.until ⟨s.now, l⟩) }
  -- `Wait::wait`
  | begins {s} (h : s.began = none) : Step s { s with began := some s.now }
  -- `after_wait`: the wait is over, and what came, what is pending and what is due is called back
  | ends {s} (timers : List Nat) (work woken : Bool) : Step s { s with timers, work, woken, wait := none, told := none }

inductive Reachable : State → Prop where
  | init : Reachable {}
  | step {s s'} (h : Reachable s) (st : Step s s') : Reachable s'

/-- What holds while the loop waits: the others know until when, and it does nothing too late, or it's being woken. And the clock
was asked before the wait began. -/
def Inv (s : State) : Prop :=
  match s.wait with
  | none => s.told = none
  | some w => ((s.told = some w.until ∧ ¬ DueBefore s w.until) ∨ (s.told = some (some 0) ∧ s.woken = true)) ∧
      w.asked ≤ s.now ∧ ∀ b, s.began = some b → w.asked ≤ b

theorem unlocks_inv {s s' : State} {timers : List Nat} {work changed : Bool} (i : Inv s)
    (h : Unlocks { s with timers, work, changed } s') : Inv s' := by
  unfold Inv at i ⊢
  cases h with
  | wakes h _ =>
    cases w : s.wait with
    | none => rw [w] at i; exact absurd (h.symm.trans i) (by simp)
    | some w' => rw [w] at i; exact ⟨.inr ⟨rfl, rfl⟩, i.2⟩
  | leaves h =>
    cases w : s.wait with
    | none => rw [w] at i; exact i
    | some w' => rw [w] at i; exact ⟨i.1.imp (fun ⟨e, _⟩ => ⟨e, h _ e⟩) id, i.2⟩

theorem inv {s : State} (h : Reachable s) : Inv s := by
  induction h with
  | init => rfl
  | @step s _ _ st ih =>
    cases st with
    | passes n =>
      unfold Inv at ih ⊢
      cases w : s.wait with
      | none => rw [w] at ih; exact ih
      | some w' => rw [w] at ih; exact ⟨ih.1, Nat.le_add_right_of_le ih.2.1, ih.2.2⟩
    | other _ _ _ h => exact unlocks_inv ih h
    | asks timers work l h due =>
      refine ⟨.inl ⟨rfl, ?_⟩, Nat.le_refl _, fun _ h => by cases h⟩
      rcases due with rfl | ⟨rfl, n⟩
      · rintro (⟨_, b⟩ | ⟨t, _, b⟩) <;> simp [Before, Wait.until] at b
      · rintro (⟨e, _⟩ | ⟨t, m, b⟩)
        · simp at e
        · exact n t m b
    | begins h =>
      unfold Inv at ih ⊢
      cases w : s.wait with
      | none => rw [w] at ih; exact ih
      | some w' => rw [w] at ih; exact ⟨ih.1, ih.2.1, fun b e => by cases e; exact ih.2.1⟩
    | ends => rfl

/-- **Theorem.** While the loop waits, it's being woken; or, if it waits at all, there's nothing for it to do, and no timer is due
before the wait ends. -/
theorem comes_in_time {s : State} (h : Reachable s) {w : Wait} (e : s.wait = some w) :
    s.woken = true ∨
      ((Before 0 w.until → s.work = false ∧ s.changed = false) ∧ ∀ t, t ∈ s.timers → ¬ Before t w.until) := by
  have i := inv h
  unfold Inv at i; rw [e] at i
  rcases i.1 with ⟨_, n⟩ | ⟨_, k⟩
  · refine .inr ⟨fun b => ⟨?_, ?_⟩, fun t m b => n (.inr ⟨t, m, b⟩)⟩
    · exact Bool.eq_false_iff.2 fun e => n (.inl ⟨.inl e, b⟩)
    · exact Bool.eq_false_iff.2 fun e => n (.inl ⟨.inr e, b⟩)
  · exact .inl k

/-- **Theorem.** The system's wait, which began at `b` and lasts for `l`, ends no later after a timer is due than what passed
between asking the clock and its beginning. -/
theorem late_by_no_more {s : State} (h : Reachable s) {w : Wait} (e : s.wait = some w) (k : s.woken = false) {b l t : Nat}
    (began : s.began = some b) (lasts : w.lasts = some l) (m : t ∈ s.timers) : b + l ≤ t + (b - w.asked) ∨ l = 0 := by
  have i := inv h
  unfold Inv at i; rw [e] at i
  rcases comes_in_time h e with c | ⟨_, c⟩
  · simp [k] at c
  · cases l with
    | zero => exact .inr rfl
    | succ l =>
      have c := c t m
      have a := i.2.2 b began
      simp only [Wait.until, lasts, Before] at c
      omega

/-- **Control.** If whoever starts a timer meanwhile woke nobody, that timer would be late: here the loop waits forever, nobody
wakes it, and one is due. -/
theorem bug_nobody_wakes_the_loop :
    ∃ s, Reachable s ∧ s.wait = some ⟨0, none⟩ ∧ s.woken = false ∧ DueBefore { s with timers := [5] } none :=
  ⟨_, Reachable.init.step (.asks [] false none rfl (.inr ⟨rfl, by simp⟩)), rfl, rfl, .inr ⟨5, by simp, trivial⟩⟩

/-- **Control.** Why the clock is asked after the callbacks (libuv asks before them): a timer is late by all that passes from
there to the wait, `n` here. -/
theorem bug_the_clock_was_asked_before (n : Nat) :
    ∃ s w b, Reachable s ∧ s.wait = some w ∧ s.woken = false ∧ s.began = some b ∧ w.lasts = some 5 ∧ 5 ∈ s.timers ∧
      b + 5 = 5 + n := by
  have h := Reachable.init.step (.asks [5] false (some 5) rfl (.inr ⟨rfl, by simp [Before, Wait.until]⟩))
  have h := (h.step (.passes n)).step (.begins rfl)
  exact ⟨_, _, _, h, rfl, rfl, rfl, rfl, by simp, by simp [Nat.add_comm]⟩

/-!
## What came is told only to who had asked for it

The wait finds that a descriptor can be read. Before the loop's thread has the lock again, another thread may stop the read that
waits for that, read what is there, and ask for the next; or close the file, and open another one that gets the same descriptor.
What the wait found is nothing to that one. So whenever something is asked for that wasn't, the loop counts one up
(`Loop::asks`), the poller says the count with each event of that descriptor (`IoWatcher::number`), and `after_wait` leaves an
event out that says an earlier number than what was asked for now has (`IoWatcher::asked`).

This is about one direction of one descriptor, to read or to write.

| here | in the code |
|---|---|
| `count` | `Loop::asks` |
| `asked` | since which number it's asked for, if it is (`IoWatcher::asked`, `events`) |
| `says` | `IoWatcher::number`; on macOS that of when this direction was asked for, which each keeps |
| `list` | Windows: what `WSAPoll` was given when the wait began: the number, and who had asked for it |
| `found` | what the wait found: the number that it says, and, for the proof alone, who had asked for it |
-/

structure Asks where
  count : Nat := 0
  asked : Option Nat := none
  says : Nat := 0
  list : Option (Nat × Nat) := none
  found : List (Nat × Nat) := []

namespace Asks

inductive Step : Asks → Asks → Prop where
  | starts {s} (h : s.asked = none) : Step s { s with count := s.count + 1, asked := some (s.count + 1), says := s.count + 1 }
  | stops {s} : Step s { s with asked := none }
  -- the other direction of the same descriptor, or another one
  | other {s} : Step s { s with count := s.count + 1, says := s.count + 1 }
  | another {s} : Step s { s with count := s.count + 1 }
  -- epoll and kqueue find what is asked for now, `WSAPoll` what was when the wait began
  | finds {s a} (h : s.asked = some a) : Step s { s with found := (s.says, a) :: s.found }
  | gives {s} : Step s { s with list := s.asked.map fun a => (s.says, a) }
  | findsGiven {s g} (h : s.list = some g) : Step s { s with found := g :: s.found }

inductive Reachable : Asks → Prop where
  | init : Reachable {}
  | step {s s'} (h : Reachable s) (st : Step s s') : Reachable s'

/-- Whoever asks now asked for it before that event was found only if it's the one that had asked then. -/
def Right (s : Asks) (f : Nat × Nat) : Prop := f.1 ≤ s.count ∧ ∀ b, s.asked = some b → b ≤ f.1 → f.2 = b

theorem inv {s : Asks} (h : Reachable s) :
    s.says ≤ s.count ∧ (∀ b, s.asked = some b → b ≤ s.says) ∧ (∀ g, s.list = some g → s.Right g) ∧
      ∀ f, f ∈ s.found → s.Right f := by
  induction h with
  | init => exact ⟨Nat.le_refl _, nofun, nofun, nofun⟩
  | @step s _ _ st ih =>
    obtain ⟨c, a, g, f⟩ := ih
    cases st with
    | starts =>
      have on {f} (h : s.Right f) :
          Right { s with count := s.count + 1, asked := some (s.count + 1), says := s.count + 1 } f :=
        ⟨Nat.le_succ_of_le h.1, fun b e l => by
          cases e
          exact absurd (Nat.le_trans l h.1) (Nat.not_succ_le_self _)⟩
      exact ⟨Nat.le_refl _, fun _ e => Nat.le_of_eq (Option.some.inj e).symm, fun x h => on (g x h), fun x h => on (f x h)⟩
    | stops => exact ⟨c, nofun, fun x h => ⟨(g x h).1, nofun⟩, fun x h => ⟨(f x h).1, nofun⟩⟩
    | other =>
      exact ⟨Nat.le_refl _, fun b e => Nat.le_succ_of_le (Nat.le_trans (a b e) c),
        fun x h => ⟨Nat.le_succ_of_le (g x h).1, (g x h).2⟩, fun x h => ⟨Nat.le_succ_of_le (f x h).1, (f x h).2⟩⟩
    | another =>
      exact ⟨Nat.le_succ_of_le c, a, fun x h => ⟨Nat.le_succ_of_le (g x h).1, (g x h).2⟩,
        fun x h => ⟨Nat.le_succ_of_le (f x h).1, (f x h).2⟩⟩
    | finds h =>
      refine ⟨c, a, g, fun x m => ?_⟩
      cases m with
      | head => exact ⟨c, fun b e _ => Option.some.inj (h.symm.trans e)⟩
      | tail _ m => exact f x m
    | gives =>
      refine ⟨c, a, fun x h => ?_, f⟩
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨c, fun b e' _ => Option.some.inj (e.symm.trans e')⟩
    | findsGiven h =>
      refine ⟨c, a, g, fun x m => ?_⟩
      cases m with
      | head => exact g _ h
      | tail _ m => exact f x m

/-- **Theorem.** What the wait found when `a` had asked for it, and says the number `n`, is told to `b` only if `b` is `a`. -/
theorem told_to_who_had_asked {s : Asks} (h : Reachable s) {n a b : Nat} (f : (n, a) ∈ s.found) (now : s.asked = some b)
    (told : b ≤ n) : a = b :=
  ((inv h).2.2.2 _ f).2 b now told

/-- **Theorem.** What the poller finds from now on is told to who asks now. -/
theorem found_and_told {s : Asks} (h : Reachable s) {b : Nat} (now : s.asked = some b) : b ≤ s.says :=
  (inv h).2.1 b now

/-- **Control.** With a number for each registration alone, as long as the descriptor is watched for anything (before, it was so),
what was there for a read that was stopped is told to the next one. -/
theorem bug_one_number_for_as_long_as_it_is_watched :
    ∃ s, Reachable s ∧ (1, 1) ∈ s.found ∧ s.asked = some 2 :=
  ⟨_, ((Reachable.init.step (.starts rfl)).step (.finds rfl)).step .stops |>.step (.starts rfl), by simp, rfl⟩

end Asks

/-!
## What can be done at once is done by whoever asks for it (spec 010 FR98)

A read of what is there already, and a write that the system takes, are done by the thread that asks for them, before it gives the
loop's lock back (`read_start`, `write` in stream.rs, where `at_once` says so); all others by the loop's thread, as before. What
the program sees then is what it sees where the loop's thread is quick: that one takes the lock whenever it's free, also
between a call's giving it back and its return to the program. So no order of answers is new, however many reads and writes
a program has on a socket (`nothing_new`). What is asked for on the loop's own thread stays with it: there it can't be that
quick.

| here | in the code |
|---|---|
| `there` | how often a read finds something: bytes, their end or an error |
| `room` | whether the system takes a write whole, or refuses it |
| `reader` | the read or the `waitReadable` that waits (`TcpObj::promise_read`): one at most, the next is refused with `EALREADY` |
| `writers` | the writes in order (`write_queue`), those too that are written and wait to be called back (`write_completed`) |
| `log` | what the program sees, in order. If it asks whether `i` has finished, the answer is whether `done i` is in it |
-/

inductive Event where
  | asked (i : Nat) | refused (i : Nat) | cancelled (i : Nat) | done (i : Nat)

structure Socket where
  there : Nat := 0
  room : Bool := true
  reader : Option Nat := none
  writers : List Nat := []
  log : List Event := []

/-- How it goes where the loop's thread does all of it. -/
inductive ByTheLoop : Socket → Socket → Prop where
  | comes {s} : ByTheLoop s { s with there := s.there + 1 }
  | changes {s} (room : Bool) : ByTheLoop s { s with room }
  | read {s} (i : Nat) (h : s.reader = none) : ByTheLoop s { s with reader := some i, log := s.log ++ [.asked i] }
  | refused {s} (i : Nat) (h : s.reader ≠ none) : ByTheLoop s { s with log := s.log ++ [.refused i] }
  | cancel {s} {i : Nat} (h : s.reader = some i) : ByTheLoop s { s with reader := none, log := s.log ++ [.cancelled i] }
  | write {s} (i : Nat) : ByTheLoop s { s with writers := s.writers ++ [i], log := s.log ++ [.asked i] }
  | reads {s} {i : Nat} (h : s.reader = some i) (t : 0 < s.there) :
      ByTheLoop s { s with reader := none, there := s.there - 1, log := s.log ++ [.done i] }
  | writes {s} {i : Nat} {w : List Nat} (h : s.writers = i :: w) (r : s.room = true) :
      ByTheLoop s { s with writers := w, log := s.log ++ [.done i] }

/-- How it goes now: so, or whoever asks does it in the same step. -/
inductive Now : Socket → Socket → Prop where
  | loop {s s'} (h : ByTheLoop s s') : Now s s'
  | readAtOnce {s} (i : Nat) (h : s.reader = none) (t : 0 < s.there) :
      Now s { s with there := s.there - 1, log := s.log ++ [.asked i] ++ [.done i] }
  | writeAtOnce {s} (i : Nat) (h : s.writers = []) (r : s.room = true) :
      Now s { s with log := s.log ++ [.asked i] ++ [.done i] }

/-- What can come of `s`, by steps of `r`. -/
inductive Comes (r : Socket → Socket → Prop) (s : Socket) : Socket → Prop where
  | none : Comes r s s
  | step {t u} (h : Comes r s t) (st : r t u) : Comes r s u

/-- **Theorem.** Whatever can come of a socket now, with all that the program has seen by then and in this order, could come of it
where the loop's thread did all of it. -/
theorem nothing_new {s s' : Socket} (h : Comes Now s s') : Comes ByTheLoop s s' := by
  induction h with
  | none => exact .none
  | @step t _ _ st ih =>
    cases st with
    | loop h => exact ih.step h
    | readAtOnce i h n =>
      have r := (ih.step (.read i h)).step (.reads rfl n)
      simpa [← h] using r
    | writeAtOnce i h r =>
      have w := (ih.step (.write i)).step (.writes (i := i) (w := []) (by simp [h]) r)
      simpa [← h] using w

#print axioms comes_in_time
#print axioms late_by_no_more
#print axioms Asks.told_to_who_had_asked
#print axioms Asks.found_and_told
#print axioms nothing_new
#print axioms bug_nobody_wakes_the_loop
#print axioms bug_the_clock_was_asked_before
#print axioms Asks.bug_one_number_for_as_long_as_it_is_watched

end EventLoopWait

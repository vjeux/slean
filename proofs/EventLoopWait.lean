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

Not here: that the system's wait ends when it was told to and as soon as the waker was written to. And the end of a session that has a socket (`Loop::closes_the_sockets_of`, spec 044 FR46): from then on nobody asks here any more, and nobody
is told; the descriptor is closed as with `close`, by whoever uses it if somebody does (`LET_GO`), and all else stays as it is until the handle's owner closes that.

The functions that this is about, as they were when it was last read against them (spec 003 FR35). (Not `Wait::wait` and
`Wait::events`, which are there once for each system.)

| here | in the code | as read |
|---|---|---|
| `Step.asks`, `begins`, `ends`: their order, and what has the lock | `engines/slean-rt-core/src/uv/event_loop.rs` `run` | `b5697dbd` |
| `Unlocks` | `engines/slean-rt-core/src/uv/event_loop.rs` `unlock` | `fc3ff067` |
| `Unlocks`, `DueBefore` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::wake` | `f40000a5` |
| `Step.asks` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::before_wait` | `601653f1` |
| `Step.asks`: how long it may last | `engines/slean-rt-core/src/uv/ev.rs` `Loop::backend_timeout` | `18a90713` |
| `Step.asks`: when the first timer is due | `engines/slean-rt-core/src/uv/ev.rs` `Loop::next_timeout` | `acfbe4fd` |
| `timers`, `Step.other` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::timer_start` | `92dfe6b2` |
| `timers`, `Step.other` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::timer_stop` | `10ce0ba3` |
| `work`, `Step.other`: something is pending | `engines/slean-rt-core/src/uv/ev.rs` `Loop::io_feed` | `44b135c0` |
| `work`, `Step.other`: a handle is to be closed | `engines/slean-rt-core/src/uv/ev.rs` `Loop::make_close_pending` | `0606ff48` |
| `changed`: a signal to be left out of the wait | `engines/slean-rt-core/src/uv/ev.rs` `Loop::block_signal` | `0a32cd92` |
| `Step.ends`; whom `Asks.found` is told to | `engines/slean-rt-core/src/uv/ev.rs` `Loop::after_wait` | `74a7710e` |
| `Asks.Step.starts` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::io_start` | `a2cfa23b` |
| `Asks.Step.stops` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::io_stop` | `50bc5182` |
| `Asks.says` | `engines/slean-rt-core/src/uv/ev.rs` `Loop::io_update` | `c241c056` |
| `Asks.asked` | `engines/slean-rt-core/src/uv/ev.rs` `IoWatcher::asked_after` | `97f69570` |
| `Now`: who may do it at once | `engines/slean-rt-core/src/uv/stream.rs` `at_once` | `b038894c` |
| `ByTheLoop.read`, `Now.readAtOnce` | `engines/slean-rt-core/src/uv/stream.rs` `read_start` | `eb42c05d` |
| `ByTheLoop.reads` | `engines/slean-rt-core/src/uv/stream.rs` `do_read` | `3a55bd6f` |
| `ByTheLoop.write` | `engines/slean-rt-core/src/uv/stream.rs` `write` | `4890d2d4` |
| `ByTheLoop.takes` | `engines/slean-rt-core/src/uv/stream.rs` `do_write` | `58b86a08` |
| `ByTheLoop.tells` | `engines/slean-rt-core/src/uv/stream.rs` `write_callbacks` | `cebf9ee6` |
| `ByTheLoop`: what the loop does when it is told | `engines/slean-rt-core/src/uv/stream.rs` `stream_io` | `e20297d7` |
| `Now.goesOut`: what is done without the lock | `engines/slean-rt-core/src/uv/stream.rs` `give` | `9956b0eb` |
| `Now.isBack` | `engines/slean-rt-core/src/uv/stream.rs` `is_back` | `b29a53ca` |
| `Now.isBack`, `ByTheLoop.takes`: what the system took | `engines/slean-rt-core/src/uv/stream.rs` `wrote` | `8a7786b7` |
| `cancelled`, `Now.connectFails` | `engines/slean-rt-core/src/uv/stream.rs` `flush_write_queue` | `d084f985` |
| `ByTheLoop.connected`, `connectFails` | `engines/slean-rt-core/src/uv/stream.rs` `stream_connect` | `b68a6ee6` |
| `ByTheLoop.close` | `engines/slean-rt-core/src/uv/stream.rs` `close` | `f592469e` |
| `ByTheLoop.close`: who closes the descriptor | `engines/slean-rt-core/src/uv/ev.rs` `Loop::close` | `386e0bec` |
| `Here.fd` | `engines/slean-rt-core/src/uv/stream.rs` `close_descriptors` | `e6799bad` |
| `ByTheLoop.destroys` | `engines/slean-rt-core/src/uv/stream.rs` `destroy` | `5f933b61` |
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
## What can be done at once is done by whoever asks for it (spec 010 FR98, FR99)

A read of what is there already, and a write that the system takes, are done by the thread that asks for them, before the call
returns (`read_start`, `write` in stream.rs, where `at_once` says so); all others by the loop's thread, as before. What the program
sees then is what it sees where the loop's thread is quick: that one takes the lock whenever it's free, also between a call's
giving it back and its return to the program. So no order of answers is new, whatever a program has going on a socket
(`nothing_new`). What is asked for on the loop's own thread stays with it: there it can't be that quick.

A write goes to the system without the loop's lock (FR99, `write`). Meanwhile the handle says so (`ev::IN_USE`), and whatever
others do, that write stays the first of the queue, unfinished, and the descriptor open (`what_is_out_stays`). Nobody waits for it:
- what others send waits behind it (`write`, `stream_io`);
- if a connection that was asked for fails, what is queued is cancelled, and so is this one if the system hasn't taken it when
  it's back (`flush_write_queue`, `wrote`);
- whoever closes the socket leaves the descriptor to the one that writes, which closes it then (`Loop::close`, `is_back`).

| here | in the code |
|---|---|
| `there` | how often a read finds something: bytes, their end or an error |
| `reader` | the read or the `waitReadable` that waits (`TcpObj::promise_read`): one at most |
| `writers` | the writes in order (`write_queue`), with what became of those that wait to be called back (`write_completed`): whether the system took all of it |
| `connecting` | `Tcp::connect_req` |
| `closed` | `close` was called (`TcpObj::closed`) |
| `out` | the write that is with the system, and whether it was cancelled meanwhile (`WriteReq::error`) |
| `fd` | the descriptor is open |
| `log` | what the program sees, in order. If it asks whether `i` has finished, the answer is whether `done i` is in it |

Not here: `shutdown`, which waits until the queue is empty, and a socket that nobody has connected yet.
-/

inductive Op where
  | read | write | connect

inductive Event where
  | asked (i : Nat) | refused (op : Op) (i : Nat) | done (i : Nat) (well : Bool) | closed

/-- A write, and what became of it. -/
abbrev Write := Nat × Option Bool

structure Socket where
  there : Nat := 0
  reader : Option Nat := none
  writers : List Write := []
  connecting : Option Nat := none
  closed : Bool := false
  log : List Event := []

/-- Where all this runs. What follows holds for each. -/
class System where
  windows : Bool

variable [System]

/-- What is asked for is refused at once: once the socket is closed, and a second read or connection while one waits; and on Windows a read or a write while it
isn't connected yet, as in Lean's runtime there (`READABLE` and `WRITABLE`, which `stream_connect` sets once it is). -/
def Refuses (s : Socket) : Op → Prop
  | .read => s.closed = true ∨ s.reader ≠ none ∨ (System.windows = true ∧ s.connecting ≠ none)
  | .write => s.closed = true ∨ (System.windows = true ∧ s.connecting ≠ none)
  | .connect => s.closed = true ∨ s.connecting ≠ none

/-- Whatever isn't finished is cancelled. -/
def cancelled (w : Write) : Write := (w.1, some (w.2.getD false))

/-- How it goes where the loop's thread does all of it, as in Lean's runtime. -/
inductive ByTheLoop : Socket → Socket → Prop where
  | comes {s} : ByTheLoop s { s with there := s.there + 1 }
  | refuses {s} (op : Op) (i : Nat) (h : Refuses s op) : ByTheLoop s { s with log := s.log ++ [.refused op i] }
  | read {s} (i : Nat) (o : s.closed = false) (h : s.reader = none) :
      ByTheLoop s { s with reader := some i, log := s.log ++ [.asked i] }
  | reads {s} {i : Nat} (h : s.reader = some i) (t : 0 < s.there) :
      ByTheLoop s { s with reader := none, there := s.there - 1, log := s.log ++ [.done i true] }
  | cancel {s} {i : Nat} (h : s.reader = some i) :
      ByTheLoop s { s with reader := none, log := s.log ++ [.done i false] }
  | write {s} (i : Nat) (o : s.closed = false) :
      ByTheLoop s { s with writers := s.writers ++ [(i, none)], log := s.log ++ [.asked i] }
  -- the system takes the first one that isn't finished, or refuses it; the first one that is finished is called back
  | takes {s} {i : Nat} {p q : List Write} (well : Bool) (o : s.closed = false) (c : s.connecting = none)
      (h : s.writers = p ++ (i, none) :: q) (f : ∀ w, w ∈ p → w.2 ≠ none) :
      ByTheLoop s { s with writers := p ++ (i, some well) :: q }
  | tells {s} {i : Nat} {well : Bool} {q : List Write} (h : s.writers = (i, some well) :: q) :
      ByTheLoop s { s with writers := q, log := s.log ++ [.done i well] }
  | connect {s} (i : Nat) (o : s.closed = false) (h : s.connecting = none) :
      ByTheLoop s { s with connecting := some i, log := s.log ++ [.asked i] }
  | connected {s} {i : Nat} (h : s.connecting = some i) :
      ByTheLoop s { s with connecting := none, log := s.log ++ [.done i true] }
  | connectFails {s} {i : Nat} (h : s.connecting = some i) :
      ByTheLoop s { s with connecting := none, writers := s.writers.map cancelled, log := s.log ++ [.done i false] }
  -- `close`, which cancels the read, and the loop's closing phase, which cancels the writes
  | close {s} (o : s.closed = false) :
      ByTheLoop s { s with closed := true, reader := none, log := s.log ++ .closed :: (s.reader.map (.done · false)).toList }
  | destroys {s} (o : s.closed = true) : ByTheLoop s { s with writers := s.writers.map cancelled }

structure Here extends Socket where
  out : Option (Nat × Bool) := none
  fd : Bool := true

/-- How it goes now. -/
inductive Now : Here → Here → Prop where
  -- nobody writes without the lock: as before, or whoever asks does it in the same step, or gives a write to the system
  | loop {s s' : Socket} {fd : Bool} (h : ByTheLoop s s') : Now ⟨s, none, fd⟩ ⟨s', none, fd && !s'.closed⟩
  | goesOut {s : Socket} {fd : Bool} (i : Nat) (o : s.closed = false) (c : s.connecting = none) (h : s.writers = []) :
      Now ⟨s, none, fd⟩ ⟨{ s with writers := [(i, none)], log := s.log ++ [.asked i] }, some (i, false), fd⟩
  | readAtOnce {h : Here} (i : Nat) (o : h.closed = false) (r : h.reader = none) (t : 0 < h.there) :
      Now h { h with there := h.there - 1, log := h.log ++ [.asked i] ++ [.done i true] }
  -- somebody does: the others do what they did before, but for what follows
  | meanwhile {s s' : Socket} {fd : Bool} {out : Nat × Bool} (h : ByTheLoop s s') (w : s'.writers.head? = s.writers.head?) :
      Now ⟨s, some out, fd⟩ ⟨s', some out, fd⟩
  | connectFails {s : Socket} {fd c : Bool} {i j : Nat} {q : List Write} (h : s.connecting = some j)
      (w : s.writers = (i, none) :: q) :
      Now ⟨s, some (i, c), fd⟩
        ⟨{ s with connecting := none, writers := (i, none) :: q.map cancelled, log := s.log ++ [.done j false] },
          some (i, true), fd⟩
  -- it's back: the system took all of it or refused it, or not all, which goes on in the queue unless it was cancelled
  | isBack {s : Socket} {fd c : Bool} {i : Nat} {q : List Write} (well : Option Bool) (w : s.writers = (i, none) :: q) :
      Now ⟨s, some (i, c), fd⟩
        ⟨{ s with writers := (i, well.or (if c then some false else none)) :: q }, none, fd && !s.closed⟩

/-- What can come of `s`, by steps of `r`. -/
inductive Comes {α : Type} (r : α → α → Prop) (s : α) : α → Prop where
  | none : Comes r s s
  | step {t u} (h : Comes r s t) (st : r t u) : Comes r s u

/-- `s`, with `r` for what became of its first write. -/
def first (s : Socket) (r : Option Bool) : Socket :=
  { s with writers := match s.writers with
      | [] => []
      | (i, _) :: q => (i, r) :: q }

/-- What others do meanwhile they can do as well if the write that is out is finished already. -/
theorem ByTheLoop.meanwhile {s s' : Socket} (h : ByTheLoop s s') {i : Nat} {q : List Write} (w : s.writers = (i, none) :: q)
    (w' : s'.writers.head? = s.writers.head?) (r : Option Bool) : ByTheLoop (first s r) (first s' r) := by
  cases h with
  | comes => exact .comes
  | refuses op i h => exact .refuses op i (by cases op <;> exact h)
  | read i o h => exact .read i o h
  | reads h t => exact .reads (s := first s r) h t
  | cancel h => exact .cancel (s := first s r) h
  | write j o =>
    have := ByTheLoop.write (s := first s r) j o
    simpa [first, w] using this
  | @takes j p q' well o c h f =>
    cases p with
    | nil => simp [h] at w'
    | cons x p =>
      rw [w] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ rfl) (f x (.head _))
  | tells h => simp [w] at h
  | connect j o h => exact .connect j o h
  | connected h => exact .connected (s := first s r) h
  | connectFails h => simp [w, cancelled] at w'
  | close o => exact .close (s := first s r) o
  | destroys o => simp [w, cancelled] at w'

/-- What holds: a write that is out is the first of the queue, unfinished, and the descriptor is open; and whatever becomes of that
write, the program's log is one that it could have where the loop's thread does all of it. -/
def Holds (h : Here) : Prop :=
  match h.out with
  | none => Comes ByTheLoop {} h.toSocket ∧ h.fd = !h.closed
  | some (i, c) => h.fd = true ∧ (∃ q, h.writers = (i, none) :: q) ∧
      ∀ r, (r = none → c = false) → Comes ByTheLoop {} (first h.toSocket r)

theorem ByTheLoop.stays_closed {s s' : Socket} (h : ByTheLoop s s') (c : s.closed = true) : s'.closed = true := by
  cases h with
  | close => rfl
  | _ => exact c

theorem holds {h : Here} (r : Comes Now {} h) : Holds h := by
  induction r with
  | none => exact ⟨.none, rfl⟩
  | @step g _ _ st ih =>
    cases st with
    | @loop s s' fd h =>
      obtain ⟨k, f⟩ := ih
      refine ⟨k.step h, ?_⟩
      have c := h.stays_closed
      simp only at f
      cases e : s.closed <;> cases e' : s'.closed <;> simp_all
    | @goesOut s fd i o c w =>
      obtain ⟨k, f⟩ := ih
      have k := k.step (.write i o)
      simp only [w, List.nil_append] at k
      refine ⟨by simpa [o] using f, ⟨[], rfl⟩, fun r _ => ?_⟩
      cases r with
      | none => exact k
      | some well => exact k.step (.takes (p := []) well o c rfl (by simp))
    | readAtOnce i o r t =>
      have on {s : Socket} (k : Comes ByTheLoop {} s) (o : s.closed = false) (r : s.reader = none) (t : 0 < s.there) :
          Comes ByTheLoop {} { s with there := s.there - 1, log := s.log ++ [.asked i] ++ [.done i true] } := by
        have k := (k.step (.read i o r)).step (.reads rfl t)
        simpa [← r] using k
      obtain ⟨s, out, fd⟩ := g
      cases out with
      | none => exact ⟨on ih.1 o r t, ih.2⟩
      | some out => exact ⟨ih.1, ih.2.1, fun x l => on (ih.2.2 x l) o r t⟩
    | @meanwhile s s' fd out h w =>
      obtain ⟨f, ⟨q, e⟩, k⟩ := ih
      refine ⟨f, ?_, fun r l => (k r l).step (h.meanwhile e w r)⟩
      have e : s.writers = _ := e
      show ∃ q, s'.writers = _
      cases e' : s'.writers with
      | nil => simp [e, e'] at w
      | cons x q' => simp only [e, e', List.head?_cons, Option.some.injEq] at w; exact ⟨q', by rw [w]⟩
    | @connectFails s fd c i j q h w =>
      obtain ⟨f, _, k⟩ := ih
      refine ⟨f, ⟨_, rfl⟩, fun r l => ?_⟩
      cases r with
      | none => simp at l
      | some well =>
        have k := (k (some well) (by simp)).step (.connectFails (s := first s _) h)
        simpa [first, w, cancelled] using k
    | @isBack s fd c i q well w =>
      obtain ⟨f, _, k⟩ := ih
      have k := k (well.or (if c then some false else none)) (by cases well <;> cases c <;> simp)
      simp only at f
      exact ⟨by simpa [first, w] using k, by simp [f]⟩

/-- **Theorem.** Whatever a program sees of a socket now, in this order, it could see where the loop's thread does all of it. -/
theorem nothing_new {h : Here} (r : Comes Now {} h) : ∃ s, Comes ByTheLoop {} s ∧ s.log = h.log := by
  have i := holds r
  unfold Holds at i
  split at i
  · exact ⟨_, i.1, rfl⟩
  · exact ⟨_, i.2.2 (some false) (by simp), rfl⟩

/-- **Theorem.** While a write is with the system, its request is the first of the queue, unfinished, so that nobody calls it back
and frees it, and the descriptor is open. -/
theorem what_is_out_stays {h : Here} (r : Comes Now {} h) {i : Nat} {c : Bool} (o : h.out = some (i, c)) :
    h.fd = true ∧ h.writers.head? = some (i, none) := by
  have k := holds r
  unfold Holds at k; rw [o] at k
  obtain ⟨f, ⟨q, w⟩, _⟩ := k
  exact ⟨f, by simp [w]⟩

/-- **Theorem.** The descriptor of a socket that was closed doesn't stay open once nobody writes to it. -/
theorem closed_in_the_end {h : Here} (r : Comes Now {} h) (c : h.closed = true) (o : h.out = none) : h.fd = false := by
  have k := holds r
  unfold Holds at k; rw [o] at k
  simp [k.2, c]

#print axioms comes_in_time
#print axioms late_by_no_more
#print axioms Asks.told_to_who_had_asked
#print axioms Asks.found_and_told
#print axioms nothing_new
#print axioms what_is_out_stays
#print axioms closed_in_the_end
#print axioms bug_nobody_wakes_the_loop
#print axioms bug_the_clock_was_asked_before
#print axioms Asks.bug_one_number_for_as_long_as_it_is_watched

end EventLoopWait

/-!
# Nobody sleeps beside work (`engines/slean-base/src/desks.rs`, spec 010 FR116)

Whoever has work puts it where the others see it. The desks' threads take from there, and sleep when they find nothing. One at a time is on
its way: whoever puts something down wakes one if none is, and whoever comes and finds something wakes the next one if there's more. So as
many come as find something, and no number says how many.

What has to hold, for any number of threads and any order of their steps: **where something lies that nobody is at, and there's a place for
one more thread, not everybody who could take it sleeps for good.**

* `someone_will_look`: then there's one who looks at what lies there before he sleeps or goes on with work of his own (`Pc.willLook`), or no
  thread sleeps at all. Whoever looks and finds something wakes the next one after that, so it holds again and again.
* `the_number_is_right`: `coming` is 1 just when one is on his way, and that one is awake and looks. So it's never left standing without
  one, and then nobody would be woken any more; also not where a thread is lost on its way (`Step.lost`).
* `goes_on`: whoever will look has a next step of his own, whatever the others do.
* `Controls`: without any one of the eight rules there's a run at whose end something lies there, a place is free, a thread sleeps and nobody
  will look. Three of the eight were in the code for some hours.

## What a step is

Each step is one operation on what others see: what lies there (a desk's lock, or the queue's), `PLACES` (one word: how many are at work, and
how many are on their way), and the list of those that sleep (its lock). Between a write of one of them and the read of another that has to come
after it lies a `SeqCst` fence, or both are `SeqCst` themselves; so there's one order of all of these steps that fits each thread's own.

A look at all desks isn't one operation. Here it's one, at the moment when it begins: what's put down after that, behind where the look is by
then, has its own `Pc.notify` still to come, and what's taken away meanwhile only leaves less to find.

`there` says whether anything lies there that a thread of the desks could begin, and `free` whether there's a place for one more. Anybody may take
a place at any time (`Step.takesAPlace`: whoever comes back from a wait doesn't wait for one); whoever gives one back looks after that.

| here | in the code | as read |
|---|---|---|
| `Step.asks`, `comes`, `another`, `noPlace` | `engines/slean-base/src/desks.rs` `one_comes` | `6933deb4` |
| `Pc.notify`, `Pc.wake`, `Pc.again` | `engines/slean-base/src/desks.rs` `wakes` | `3bbc3ed1` |
| `Pc.more`, `Step.givesAPlace` | `engines/slean-base/src/desks.rs` `looks_for_one` | `fda2b434` |
| `Step.givesAPlace`: who rests | `engines/slean-base/src/desks.rs` `rests` | `c6980763` |
| the same: who worked beside others | `engines/slean-base/src/desks.rs` `occupies` | `b9b9052d` |
| the same: whoever ends a run, for the threads that are in it | `engines/slean-base/src/desks.rs` `Run::gives_its_places` | `51d96ef5` |
| the same: who goes into a run that's over, or out of one while he rests | `engines/slean-base/src/desks.rs` `in_run` | `7db24861` |
| the same: whether that's so | `engines/slean-base/src/desks.rs` `Desk::is_in` | `1573cbe1` |
| the same: for threads that aren't the desks' | `engines/slean-base/src/desks.rs` `has_back` | `401d762e` |
| `State.arrives` | `engines/slean-base/src/desks.rs` `arrives` | `7b95eceb` |
| `Pc.found`: it lies on his desk before `arrives` | `engines/slean-base/src/desks.rs` `Items::next` | `99ef5885` |
| `Pc.look`, `Step.isDone` | `engines/slean-base/src/desks.rs` `sits` | `7682af9d` |
| `Step.finds`, `isThere` and `tellsOfMore`, where it leaves there what it has found | `engines/slean-base/src/desks.rs` `is_away_for` | `6c169309` |
| `Pc.nothing`, `Pc.listed`, `Pc.gave`, `Pc.last` | `engines/slean-base/src/desks.rs` `Sleeper::lies_down` | `259c4e01` |
| `Step.told` | `engines/slean-base/src/desks.rs` `Sleeper::sleeps` | `8c6d5c44` |
| `Step.ends`: only one that's past his last look | `engines/slean-base/src/desks.rs` `is_asleep` | `0ff869d8` |
| the same: for a process | `engines/slean-base/src/desks.rs` `end` | `2a411ad9` |
| the same: to do what a refused thread was to do, and no more as one of the desks' | `engines/slean-base/src/desks.rs` `goes_over` | `6be8e21d` |
| the same: he does that | `engines/slean-base/src/desks.rs` `Sleeper::does` | `c689fe19` |
| `Step.lost` | `engines/slean-base/src/desks.rs` `is_lost` | `71f10d10` |
| `Step.lost`: somebody looks after it | `engines/slean-base/src/desks.rs` `looks_again` | `99d20362` |

A thread that keeps something of the run that it worked for last takes nothing of another one's before it has let go of that, and it does the same before it lies down. That can take any
time. So it leaves there what it has seen (`there` stays true), isn't on its way any more, and looks for another one; after that it looks again (`Step.isDone`).

Not here: which piece it is and whether this thread may begin it (`Pass`, and a run's own number of threads: whoever gives back a place of a run
looks after that, too), and what comes of the work. For those there are the tests of desks.rs and slean-rt-core's tests/desks_apart.rs.
-/

namespace NobodySleepsBesideWork

/-- Where a thread is. -/
inductive Pc where
  /-- At work, or not one of the desks'; or not there (yet). Whatever it puts down it tells of. -/
  | works
  /-- It has put something down, given a place back, or seen that there's more; it hasn't looked yet whether one is on his way. -/
  | notify
  /-- It has said that one comes, and looks who sleeps. -/
  | wake
  /-- It got nobody and took that back; it looks at the list of those that sleep once more. -/
  | again
  /-- It looks for something to do. -/
  | look
  /-- It has found something, which lies on its desk. -/
  | found
  /-- It has said that it isn't on its way any more, and looks whether there's more. -/
  | more
  /-- It found nothing, and isn't on the list yet. -/
  | nothing
  /-- It's on the list, and has its place still. -/
  | listed
  /-- It has given its place back. -/
  | gave
  /-- It isn't on its way any more, and looks once more. -/
  | last
  /-- It saw something in that look, and has said that one comes: itself. -/
  | getsUp
  | asleep
deriving DecidableEq

/-- Whether it looks once more at what lies there before it sleeps or goes on with its work. -/
def Pc.willLook : Pc → Bool
  | .works | .asleep => false
  | _ => true

/-- Whether it's on the list of those that sleep. -/
def Pc.isListed : Pc → Bool
  | .listed | .gave | .last | .asleep => true
  | _ => false

/-- What the steps rest on; each can be left out (`Controls`). -/
structure Rules where
  /-- Whoever finds nothing looks once more, being on the list. -/
  looksOnceMore : Bool := true
  /-- And that after he has said that he isn't on his way any more. -/
  saysItFirst : Bool := true
  /-- Whoever finds something says that he's there, and *then* looks whether there's more. -/
  thenMore : Bool := true
  /-- Whoever gets nobody to wake looks at the list once more after he has taken back that one comes. -/
  looksAtTheList : Bool := true
  /-- Whoever gives a place back looks whether somebody could have it. -/
  looksForOne : Bool := true
  /-- A thread that's lost on its way isn't on its way any more. -/
  lostIsSaid : Bool := true
  /-- And whoever ends its run looks whether somebody could have its place. -/
  looksAfterTheLost : Bool := true
  /-- Who ends because another one needs his room, or does what that one was to do, is past his last look. -/
  endsAsleep : Bool := true

structure State where
  there : Bool := false
  free : Bool := true
  /-- How many are on their way, by the word that all threads go by. -/
  coming : Nat := 0
  pc : Nat → Pc := fun _ => .works
  /-- Whose that is: one that was woken or started and hasn't arrived (`COMES`), or whoever is about to wake one. -/
  comes : Nat → Bool := fun _ => false

namespace State

/-- `t` is at `p` now. -/
def to (s : State) (t : Nat) (p : Pc) : State := { s with pc := fun u => if u = t then p else s.pc u }

/-- `t` isn't on its way any more, if it was. -/
def arrives (s : State) (t : Nat) : State :=
  if s.comes t then { s with coming := s.coming - 1, comes := fun u => if u = t then false else s.comes u } else s

/-- One comes, and that's `t`'s to see to. -/
def one (s : State) (t : Nat) : State := { s with coming := s.coming + 1, comes := fun u => if u = t then true else s.comes u }

/-- What `t` had to see to is `u`'s from now on: it's `u` that comes. -/
def hands (s : State) (t u : Nat) : State := { s with comes := fun v => if v = u then true else if v = t then false else s.comes v }

end State

/-- One step of the thread `t`. -/
inductive Step (r : Rules) (t : Nat) : State → State → Prop where
  | puts {s} (h : s.pc t = .works) : Step r t s { (s.to t .notify) with there := true }
  /-- Somebody who is at work takes what there was: its maker, who does it himself, or one who waits for it. -/
  | takes {s} (h : s.pc t = .works) : Step r t s { s with there := false }
  | takesAPlace {s} (h : s.pc t = .works) : Step r t s { s with free := false }
  | givesAPlace {s} (h : s.pc t = .works) : Step r t s { (if r.looksForOne then s.to t .notify else s) with free := true }
  /-- One is on his way already. -/
  | another {s} (h : s.pc t = .notify) (hc : s.coming ≠ 0) : Step r t s (s.to t .works)
  | noPlace {s} (h : s.pc t = .notify) (hf : s.free = false) : Step r t s (s.to t .works)
  | isGone {s} (h : s.pc t = .notify) (hn : s.there = false) : Step r t s (s.to t .works)
  /-- (The place is his from now on: there may be another one, or none.) -/
  | comes {s} (isFree : Bool) (h : s.pc t = .notify) (hc : s.coming = 0) (hf : s.free = true) :
      Step r t s { (s.to t .wake).one t with free := isFree }
  /-- One that's on the list gets off it and comes: one that sleeps, or one that's about to and hasn't slept yet, who finds that he was woken. -/
  | wakes {s} (u : Nat) (h : s.pc t = .wake) (hu : (s.pc u).isListed = true) (hc : s.comes u = false) :
      Step r t s (((s.to t .works).to u .look).hands t u)
  /-- A new one is started. -/
  | starts {s} (u : Nat) (h : s.pc t = .wake) (hu : s.pc u = .works) (hc : s.comes u = false) :
      Step r t s (((s.to t .works).to u .look).hands t u)
  /-- Nobody is on the list, and the system gives no thread. -/
  | getsNobody {s} (h : s.pc t = .wake) :
      Step r t s { ((s.to t (if r.looksAtTheList then .again else .works)).arrives t) with free := true }
  | somebody {s} (h : s.pc t = .again) : Step r t s (s.to t .notify)
  | nobody {s} (h : s.pc t = .again) (hn : ∀ u, (s.pc u).isListed = false) : Step r t s (s.to t .works)
  /-- One of the desks' is done with what it was at, and looks for something else; it isn't on its way anywhere. -/
  | isDone {s} (h : s.pc t = .works) : Step r t s (s.to t .look)
  | finds {s} (isMore : Bool) (h : s.pc t = .look) (ht : s.there = true) : Step r t s { (s.to t .found) with there := isMore }
  | isThere {s} (h : s.pc t = .found) : Step r t s ((s.to t (if r.thenMore then .more else .works)).arrives t)
  | tellsOfMore {s} (h : s.pc t = .more) : Step r t s (s.to t .notify)
  | findsNothing {s} (h : s.pc t = .look) (hn : s.there = false) : Step r t s (s.to t .nothing)
  | lists {s} (h : s.pc t = .nothing) : Step r t s (s.to t .listed)
  | gives {s} (h : s.pc t = .listed) : Step r t s { (s.to t .gave) with free := true }
  | says {s} (h : s.pc t = .gave) (hr : r.saysItFirst = true) :
      Step r t s ((s.to t (if r.looksOnceMore then .last else .asleep)).arrives t)
  | saysNothingYet {s} (h : s.pc t = .gave) (hr : r.saysItFirst = false) : Step r t s (s.to t .last)
  | sleeps {s} (h : s.pc t = .last) (hn : s.there = false ∨ s.free = false ∨ s.coming ≠ 0) : Step r t s ((s.to t .asleep).arrives t)
  | seesSomething {s} (isFree : Bool) (h : s.pc t = .last) (hc : s.coming = 0) (hf : s.free = true) :
      Step r t s { (s.to t .getsUp).one t with free := isFree }
  | getsUp {s} (h : s.pc t = .getsUp) : Step r t s (s.to t .look)
  /-- It gets off the list and does what it was told (it gives its memory back); then it lies down again. -/
  | told {s} (h : s.pc t = .asleep) : Step r t s (s.to t .nothing)
  /-- A process is refused its room by the system, and `u` ends for it; or a thread is, and `u` does what that one was to do. He's off the list, and isn't there any more, or isn't one
  of the desks' (`Pc.works`): what he puts down then he tells of, as anybody. What he would still have looked at he leaves. -/
  | ends {s} (u : Nat) (h : s.pc t = .works) (hu : s.pc u = .asleep ∨ r.endsAsleep = false ∧ (s.pc u).isListed = true) :
      Step r t s ((s.to u .works).arrives u)
  /-- The thread stops for good, on its way or at work. Whoever ends its run looks for one after that: it's `t` that's said to do so here. -/
  | lost {s} (h : s.pc t = .look ∨ s.pc t = .found ∨ s.pc t = .works) :
      Step r t s { (let s' := s.to t (if r.looksAfterTheLost then .notify else .works); if r.lostIsSaid then s'.arrives t else s') with free := true }

inductive Reachable (r : Rules) : State → Prop where
  | init : Reachable r {}
  | step {s s' : State} (t : Nat) (h : Reachable r s) (st : Step r t s s') : Reachable r s'

/-- What holds after each step. -/
structure Inv (s : State) : Prop where
  /-- Whoever comes is awake, and one that looks before he does anything else. -/
  looks : ∀ t, s.comes t = true →
    s.pc t = .wake ∨ s.pc t = .look ∨ s.pc t = .found ∨ s.pc t = .nothing ∨ s.pc t = .listed ∨ s.pc t = .gave ∨ s.pc t = .getsUp
  same : ∀ t u, s.comes t = true → s.comes u = true → t = u
  one : ∀ t, s.comes t = true → s.coming = 1
  none : (∀ t, s.comes t = false) → s.coming = 0
  who : ∀ t, s.pc t = .wake ∨ s.pc t = .getsUp → s.comes t = true
  sleeps : s.there = true → s.free = true → (∃ t, (s.pc t).willLook = true) ∨ ∀ t, (s.pc t).isListed = false

theorem inv_init : Inv {} := by constructor <;> simp [Pc.isListed]

/-- Who's asleep isn't on his way, so nothing is left to him as he ends. -/
theorem inv_ends {s : State} (I : Inv s) {u : Nat} (hu : s.pc u = .asleep) : Inv ((s.to u .works).arrives u) := by
  obtain ⟨looks, same, one, none, who, sleeps⟩ := I
  have hc : s.comes u = false := by
    cases h : s.comes u with
    | false => rfl
    | true => have := looks u h; simp [hu] at this
  constructor <;> simp only [State.to, State.arrives, hc, Bool.false_eq_true, reduceIte] <;> grind [Pc.willLook, Pc.isListed]

theorem inv_step {t : Nat} {s s' : State} (I : Inv s) (st : Step {} t s s') : Inv s' := by
  by_cases e : ∃ u, s.pc u = .asleep ∧ s' = (s.to u .works).arrives u
  · obtain ⟨u, hu, rfl⟩ := e
    exact inv_ends I hu
  obtain ⟨looks, same, one, none, who, sleeps⟩ := I
  have hc : s.comes t = true ∨ s.comes t = false := by cases s.comes t <;> simp
  rcases hc with hc | hc
  all_goals
    cases st with
    | ends u h hu => exact absurd ⟨u, by simpa using hu, rfl⟩ e
    | _ =>
      clear e
      constructor <;> (try simp only [State.to, State.arrives, State.one, State.hands] at *) <;>
        (try simp only [hc, Bool.false_eq_true, reduceIte]) <;> grind [Pc.willLook, Pc.isListed]

theorem inv {s : State} (h : Reachable {} s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step t _ st ih => exact inv_step ih st

/-- **Theorem 1.** Something lies there that nobody is at, and there's a place for one more: then somebody looks at it before he sleeps, or
nobody sleeps at all. -/
theorem someone_will_look {s : State} (h : Reachable {} s) (there : s.there = true) (free : s.free = true) :
    (∃ t, (s.pc t).willLook = true) ∨ ∀ t, s.pc t ≠ .asleep := by
  rcases (inv h).sleeps there free with h | h
  · exact .inl h
  · exact .inr fun t e => by have := h t; simp [e, Pc.isListed] at this

/-- **Theorem 2.** `coming` is never more than 1, and it's 1 just when one is on his way: who's awake, and looks before he does anything else. -/
theorem the_number_is_right {s : State} (h : Reachable {} s) :
    s.coming ≤ 1 ∧ (s.coming = 1 ↔ ∃ t, s.comes t = true) ∧ ∀ t, s.comes t = true → (s.pc t).willLook = true := by
  have I := inv h
  have hc : (∃ u, s.comes u = true) ∨ ∀ u, s.comes u = false := by
    by_cases h : ∃ u, s.comes u = true
    · exact .inl h
    · exact .inr fun u => by simpa using fun hu => h ⟨u, hu⟩
  refine ⟨?_, ⟨fun h1 => ?_, fun ⟨t, ht⟩ => I.one t ht⟩, fun t ht => ?_⟩
  · rcases hc with ⟨u, hu⟩ | hn
    · exact Nat.le_of_eq (I.one u hu)
    · exact (I.none hn).symm ▸ Nat.zero_le 1
  · rcases hc with hu | hn
    · exact hu
    · have := I.none hn; omega
  · rcases I.looks t ht with e | e | e | e | e | e | e <;> simp [e, Pc.willLook]

/-- **Theorem 3.** Whoever will look has a next step, whatever the others do meanwhile, and none of these steps waits for anybody. -/
theorem goes_on {s : State} {t : Nat} (h : (s.pc t).willLook = true) : ∃ s', Step {} t s s' ∧ s'.pc t ≠ s.pc t := by
  cases e : s.pc t with
  | works | asleep => simp [e, Pc.willLook] at h
  | notify =>
    by_cases hc : s.coming = 0
    · cases hf : s.free with
      | true => exact ⟨_, .comes true e hc hf, by simp [State.to, State.one]⟩
      | false => exact ⟨_, .noPlace e hf, by simp [State.to]⟩
    · exact ⟨_, .another e hc, by simp [State.to]⟩
  | wake => exact ⟨_, .getsNobody e, by simp only [State.arrives, State.to]; split <;> simp⟩
  | again => exact ⟨_, .somebody e, by simp [State.to]⟩
  | look =>
    cases ht : s.there with
    | true => exact ⟨_, .finds true e ht, by simp [State.to]⟩
    | false => exact ⟨_, .findsNothing e ht, by simp [State.to]⟩
  | found => exact ⟨_, .isThere e, by simp only [State.arrives, State.to]; split <;> simp⟩
  | more => exact ⟨_, .tellsOfMore e, by simp [State.to]⟩
  | nothing => exact ⟨_, .lists e, by simp [State.to]⟩
  | listed => exact ⟨_, .gives e, by simp [State.to]⟩
  | gave => exact ⟨_, .says e rfl, by simp only [State.arrives, State.to]; split <;> simp⟩
  | last =>
    by_cases hs : s.there = false ∨ s.free = false ∨ s.coming ≠ 0
    · exact ⟨_, .sleeps e hs, by cases hc : s.comes t <;> simp [State.arrives, State.to, hc]⟩
    · simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_false] at hs
      exact ⟨_, .seesSomething true e hs.2.2 hs.2.1, by simp [State.to, State.one]⟩
  | getsUp => exact ⟨_, .getsUp e, by simp [State.to]⟩

/-! ## Controls

Each rule left out, and the run that goes wrong: at its end something lies there, there's a place, a thread sleeps, and nobody will look. The
threads are 0, who hands in work and does some himself, and the desks' 1 and 2. -/

namespace Controls

/-- It goes wrong. -/
def Fails (s : State) : Prop := s.there = true ∧ s.free = true ∧ (∃ t, s.pc t = .asleep) ∧ ∀ t, (s.pc t).willLook = false

/-- Thread 1 finds no place just before 0 gives his back, and 0 doesn't look any more. -/
theorem without_the_last_look : ∃ s, Reachable { looksOnceMore := false } s ∧ Fails s := by
  have h := Reachable.init (r := { looksOnceMore := false })
  have h := h.step 0 (.takesAPlace rfl)
  have h := h.step 0 (.isDone rfl)
  have h := h.step 0 (.findsNothing rfl rfl)
  have h := h.step 0 (.lists rfl)
  have h := h.step 1 (.puts rfl)
  have h := h.step 1 (.noPlace rfl rfl)
  have h := h.step 0 (.gives rfl)
  have h := h.step 0 (.says rfl rfl)
  exact ⟨_, h, rfl, rfl, ⟨0, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- What 0 puts down is left to 1, who's said to come still, and who sees in his last look that somebody comes: himself. -/
theorem who_says_it_after_that_look : ∃ s, Reachable { saysItFirst := false } s ∧ Fails s := by
  have h := Reachable.init (r := { saysItFirst := false })
  have h := h.step 0 (.givesAPlace rfl)
  have h := h.step 0 (.comes true rfl rfl rfl)
  have h := h.step 0 (.starts 1 rfl rfl rfl)
  have h := h.step 1 (.findsNothing rfl rfl)
  have h := h.step 0 (.puts rfl)
  have h := h.step 0 (.another rfl (by decide))
  have h := h.step 1 (.lists rfl)
  have h := h.step 1 (.gives rfl)
  have h := h.step 1 (.saysNothingYet rfl rfl)
  have h := h.step 1 (.sleeps rfl (by decide))
  exact ⟨_, h, rfl, rfl, ⟨1, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- 2 comes and finds something, and there's more; 0 sleeps on. -/
theorem who_finds_something_and_wakes_nobody : ∃ s, Reachable { thenMore := false } s ∧ Fails s := by
  have h := Reachable.init (r := { thenMore := false })
  have h := h.step 0 (.isDone rfl)
  have h := h.step 0 (.findsNothing rfl rfl)
  have h := h.step 0 (.lists rfl)
  have h := h.step 0 (.gives rfl)
  have h := h.step 0 (.says rfl rfl)
  have h := h.step 0 (.sleeps rfl (by decide))
  have h := h.step 1 (.puts rfl)
  have h := h.step 1 (.comes true rfl rfl rfl)
  have h := h.step 1 (.starts 2 rfl rfl rfl)
  have h := h.step 2 (.finds true rfl rfl)
  have h := h.step 2 (.isThere rfl)
  exact ⟨_, h, rfl, rfl, ⟨0, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- 0 lies down while 1 looks for somebody, and leaves it to the one who comes; and there's none. -/
theorem who_gets_nobody_and_looks_no_more : ∃ s, Reachable { looksAtTheList := false } s ∧ Fails s := by
  have h := Reachable.init (r := { looksAtTheList := false })
  have h := h.step 0 (.isDone rfl)
  have h := h.step 0 (.findsNothing rfl rfl)
  have h := h.step 1 (.puts rfl)
  have h := h.step 1 (.comes true rfl rfl rfl)
  have h := h.step 0 (.lists rfl)
  have h := h.step 0 (.gives rfl)
  have h := h.step 0 (.says rfl rfl)
  have h := h.step 0 (.sleeps rfl (by decide))
  have h := h.step 1 (.getsNobody rfl)
  exact ⟨_, h, rfl, rfl, ⟨0, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- 1 has the last place and gives it back. -/
theorem who_gives_a_place_back_and_says_nothing : ∃ s, Reachable { looksForOne := false } s ∧ Fails s := by
  have h := Reachable.init (r := { looksForOne := false })
  have h := h.step 0 (.isDone rfl)
  have h := h.step 0 (.findsNothing rfl rfl)
  have h := h.step 0 (.lists rfl)
  have h := h.step 0 (.gives rfl)
  have h := h.step 0 (.says rfl rfl)
  have h := h.step 0 (.sleeps rfl (by decide))
  have h := h.step 1 (.takesAPlace rfl)
  have h := h.step 1 (.puts rfl)
  have h := h.step 1 (.noPlace rfl rfl)
  have h := h.step 1 (.givesAPlace rfl)
  exact ⟨_, h, rfl, rfl, ⟨0, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- 2 is lost on his way; from then on everybody leaves it to him. -/
theorem who_is_lost_and_still_said_to_come : ∃ s, Reachable { lostIsSaid := false } s ∧ Fails s := by
  have h := Reachable.init (r := { lostIsSaid := false })
  have h := h.step 0 (.isDone rfl)
  have h := h.step 0 (.findsNothing rfl rfl)
  have h := h.step 0 (.lists rfl)
  have h := h.step 0 (.gives rfl)
  have h := h.step 0 (.says rfl rfl)
  have h := h.step 0 (.sleeps rfl (by decide))
  have h := h.step 1 (.givesAPlace rfl)
  have h := h.step 1 (.comes true rfl rfl rfl)
  have h := h.step 1 (.starts 2 rfl rfl rfl)
  have h := h.step 2 (.lost (.inl rfl))
  have h := h.step 2 (.another rfl (by decide))
  have h := h.step 1 (.puts rfl)
  have h := h.step 1 (.another rfl (by decide))
  exact ⟨_, h, rfl, rfl, ⟨0, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- 1 has the last place, and has put something down for others when it's lost; whoever ends its run looks for nobody. -/
theorem who_looks_after_a_lost_one_and_wakes_nobody : ∃ s, Reachable { looksAfterTheLost := false } s ∧ Fails s := by
  have h := Reachable.init (r := { looksAfterTheLost := false })
  have h := h.step 0 (.isDone rfl)
  have h := h.step 0 (.findsNothing rfl rfl)
  have h := h.step 0 (.lists rfl)
  have h := h.step 0 (.gives rfl)
  have h := h.step 0 (.says rfl rfl)
  have h := h.step 0 (.sleeps rfl (by decide))
  have h := h.step 1 (.takesAPlace rfl)
  have h := h.step 1 (.puts rfl)
  have h := h.step 1 (.noPlace rfl rfl)
  have h := h.step 1 (.lost (.inr (.inr rfl)))
  exact ⟨_, h, rfl, rfl, ⟨0, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

/-- 2 sleeps, and 1 is on his way still when 0 puts something down, so it's left to his last look. And he ends for another one before that. -/
theorem who_ends_before_his_last_look : ∃ s, Reachable { endsAsleep := false } s ∧ Fails s := by
  have h := Reachable.init (r := { endsAsleep := false })
  have h := h.step 2 (.isDone rfl)
  have h := h.step 2 (.findsNothing rfl rfl)
  have h := h.step 2 (.lists rfl)
  have h := h.step 2 (.gives rfl)
  have h := h.step 2 (.says rfl rfl)
  have h := h.step 2 (.sleeps rfl (by decide))
  have h := h.step 0 (.givesAPlace rfl)
  have h := h.step 0 (.comes true rfl rfl rfl)
  have h := h.step 0 (.starts 1 rfl rfl rfl)
  have h := h.step 1 (.findsNothing rfl rfl)
  have h := h.step 1 (.lists rfl)
  have h := h.step 1 (.gives rfl)
  have h := h.step 0 (.puts rfl)
  have h := h.step 0 (.another rfl (by decide))
  have h := h.step 0 (.ends 1 rfl (.inr ⟨rfl, rfl⟩))
  exact ⟨_, h, rfl, rfl, ⟨2, rfl⟩, fun | 0 | 1 | 2 | _ + 3 => rfl⟩

end Controls

#print axioms someone_will_look
#print axioms the_number_is_right
#print axioms goes_on
#print axioms Controls.without_the_last_look
#print axioms Controls.who_says_it_after_that_look
#print axioms Controls.who_finds_something_and_wakes_nobody
#print axioms Controls.who_gets_nobody_and_looks_no_more
#print axioms Controls.who_gives_a_place_back_and_says_nothing
#print axioms Controls.who_is_lost_and_still_said_to_come
#print axioms Controls.who_looks_after_a_lost_one_and_wakes_nobody
#print axioms Controls.who_ends_before_his_last_look

end NobodySleepsBesideWork

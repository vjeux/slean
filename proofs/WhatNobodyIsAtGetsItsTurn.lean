/-!
# What nobody is at gets its turn (spec 010 FR116)

Slean's own threads do two kinds of things. They *help*: they take a part of what somebody is at who would do it alone as well (`desks::each`). And they do what nobody
else is at: a module, a session, a `later`, or work whose maker has too little stack for it. Those wait in the queue until a thread begins them.

If threads may help as long as there's anything to help with, then what waits may wait for ever: others hand in one `each` after the other, and there's always something
to cut. (Found on Dec 28 by a test that took minutes in a build without optimizations.) So: **what nobody is at comes before help.**

* `one_more_at_most`: from the moment on when something waits in the queue, each thread begins one more item of help at most, however much the others hand in, and however
  long that goes on: the one that it was about to begin, having looked before that.
* `who_looks_takes_one_that_waits`: and a thread that looks after that takes one that waits: the first in their order.
* `it_comes_nearer`: with each that's taken it gets nearer to the front, and only what's more urgent can be put before it.
* `Controls`: where helping comes first, or where one who helps doesn't leave between two items, there's a run in which it waits while a thread begins `n` items of help, for
  each `n`.

So whatever waits is begun after finitely many items, as long as only finitely many that are more urgent are handed in, and one of those who help comes to the end of an
item. What's asked of an item is just that: that it ends.

| here | in the code | as read |
|---|---|---|
| `State.queue`: what needs a thread | `engines/slean-base/src/desks.rs` `Job::new` | `a198f7a0` |
| the same: it comes before all help, whatever the ranks | `engines/slean-base/src/desks.rs` `Level::of` | `6d8ea2c2` |
| `Step.puts` | `engines/slean-base/src/desks.rs` `Queue::puts` | `4987e8ad` |
| `State.queue`: only what may begin, and the first of it | `engines/slean-base/src/desks.rs` `Queue::first` | `02c63a95` |
| whether there is any (`HIGHEST`) | `engines/slean-base/src/desks.rs` `in_queue` | `164b361a` |
| `Step.comes` | `engines/slean-base/src/desks.rs` `sits` | `7682af9d` |
| `Step.takes`, `Step.seesNone`: the queue comes first | `engines/slean-base/src/desks.rs` `next` | `87cb27b8` |
| the same | `engines/slean-base/src/desks.rs` `from_the_queue` | `34171a3e` |
| `Step.begins`: a part of what lies on a desk | `engines/slean-base/src/desks.rs` `looks_at_the_desks` | `5281d97a` |
| `Step.goesOn`, `Step.leaves` | `engines/slean-base/src/desks.rs` `Items::next` | `99ef5885` |
| the same: whether anything waits | `engines/slean-base/src/desks.rs` `Items::is_wanted_elsewhere` | `c6c3dd7a` |
| the same | `engines/slean-base/src/desks.rs` `is_outranked` | `913ae3c3` |
| `Step.leaves`: what stays behind is help still | `engines/slean-base/src/desks.rs` `Items::leaves` | `ccf58de9` |

Not here:
* that a thread sees what others have written at once: whoever helps asks between two items by an atomic word that it reads with `Relaxed`, and may see the old value for as long as the
  processors take to tell each other;
* help that lies in the queue, since somebody has left it: it comes after all that needs a thread, and its maker does it if nobody else does (proofs/WhoWaitsIsNotLeftAlone.lean);
* one who is at something that needs a thread, which has several items: it leaves that only for something more urgent of the kind, and is `away` here;
* that a thread looks at all: where a place is free somebody does (proofs/NobodySleepsBesideWork.lean). Where as many threads as there are places are at something of their own that has no
  end, nobody does, as with as many endless processes of official Lake's.
-/

namespace WhatNobodyIsAtGetsItsTurn

/-- What one of slean's threads is at. -/
inductive Pc where
  /-- At something that nobody else is at, or it sleeps, or waits. -/
  | away
  /-- It looks for something. -/
  | looks
  /-- It has seen nothing that waits, and is about to take a part of what somebody is at. -/
  | seesNone
  /-- At an item of that. -/
  | helps
  /-- Between two items. -/
  | between
deriving DecidableEq

structure Rules where
  /-- Whoever looks takes what waits, if there's any, and helps only if there's none. -/
  waitsFirst : Bool := true
  /-- Whoever helps leaves between two items if anything waits. -/
  leaves : Bool := true

structure State where
  /-- What waits there and may begin, in the order in which it's taken: by urgency, and by age. -/
  queue : List Nat := []
  pc : Nat → Pc := fun _ => .away
  /-- How many items of help each thread has begun since `q` waits. (For the statement alone.) -/
  since : Nat → Nat := fun _ => 0

namespace State
def to (s : State) (t : Nat) (p : Pc) : State := { s with pc := fun k => if k = t then p else s.pc k }
end State

/-- The steps of the threads and of all others, for one thing `q` that somebody puts there. -/
inductive Step (r : Rules) (q : Nat) : State → State → Prop where
  /-- Somebody puts `x` there: behind what's there already, or before some of it, if it's more urgent. `q` begins to wait with that. -/
  | puts {s} (x : Nat) (before behind : List Nat) (e : s.queue = before ++ behind) (new : x ∉ s.queue) :
      Step r q s { s with queue := before ++ x :: behind, since := fun k => if x = q then 0 else s.since k }
  /-- A thread is through with what it was at, or was woken, and looks. -/
  | comes {s} (t : Nat) (h : s.pc t = .away) : Step r q s (s.to t .looks)
  /-- It takes the first one that waits. -/
  | takes {s} (t x : Nat) (rest : List Nat) (h : s.pc t = .looks) (e : s.queue = x :: rest) : Step r q s { s.to t .away with queue := rest }
  /-- It sees none that waits. (Or, without the first rule, it doesn't mind.) -/
  | seesNone {s} (t : Nat) (h : s.pc t = .looks) (e : r.waitsFirst = true → s.queue = []) : Step r q s (s.to t .seesNone)
  /-- There's nothing to help with either. -/
  | sleeps {s} (t : Nat) (h : s.pc t = .seesNone) : Step r q s (s.to t .away)
  /-- It begins an item of help. Whoever made that may have handed it in just now: there's always some. -/
  | begins {s} (t : Nat) (h : s.pc t = .seesNone) : Step r q s { s.to t .helps with since := fun k => if k = t then s.since t + 1 else s.since k }
  | ends {s} (t : Nat) (h : s.pc t = .helps) : Step r q s (s.to t .between)
  /-- It goes on with the next one, if nothing waits. (Or, without the second rule, it doesn't mind.) -/
  | goesOn {s} (t : Nat) (h : s.pc t = .between) (e : r.leaves = true → s.queue = []) : Step r q s (s.to t .seesNone)
  /-- It leaves the rest, or there's none, and looks. -/
  | leaves {s} (t : Nat) (h : s.pc t = .between) : Step r q s (s.to t .looks)

inductive Reachable (r : Rules) (q : Nat) : State → Prop where
  | init : Reachable r q {}
  | step {s s'} : Reachable r q s → Step r q s s' → Reachable r q s'

/-- While `q` waits, a thread that has begun an item since is at it, or between two, or looks, or away: it won't begin another one before it has looked. -/
structure Inv (q : Nat) (s : State) : Prop where
  most : ∀ t, q ∈ s.queue → s.since t ≤ 1
  before : ∀ t, q ∈ s.queue → s.pc t = .seesNone → s.since t = 0

theorem inv {q : Nat} {s : State} (h : Reachable {} q s) : Inv q s := by
  induction h with
  | init => constructor <;> simp
  | step _ st ih =>
    obtain ⟨most, before⟩ := ih
    cases st <;> constructor <;> simp only [State.to] at * <;> grind

/-- **From the moment on when `q` waits, each thread begins one more item of help at most.** -/
theorem one_more_at_most {q : Nat} {s : State} (h : Reachable {} q s) (waits : q ∈ s.queue) (t : Nat) : s.since t ≤ 1 := (inv h).most t waits

/-- Whoever looks while something waits takes one that waits: there's no other step for it. -/
theorem who_looks_takes_one_that_waits {q : Nat} {s s' : State} {t : Nat} (waits : s.queue ≠ []) (h : s.pc t = .looks) (st : Step {} q s s') (his : s'.pc t ≠ .looks) :
    ∃ x rest, s.queue = x :: rest ∧ s'.queue = rest := by
  cases st with
  | takes u x rest hu e => exact ⟨x, rest, e, rfl⟩
  | _ => simp only [State.to] at * <;> grind

theorem takeWhile_of_mem {q : Nat} {a b : List Nat} (h : q ∈ a) : (a ++ b).takeWhile (· != q) = a.takeWhile (· != q) := by
  induction a with
  | nil => simp at h
  | cons x a ih =>
    by_cases e : x = q
    · simp [e]
    · simp [e, ih (by simpa [Ne.symm e] using h)]

theorem takeWhile_of_not_mem {q : Nat} {a b : List Nat} (h : q ∉ a) : (a ++ b).takeWhile (· != q) = a ++ b.takeWhile (· != q) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have ⟨hx, ha⟩ : q ≠ x ∧ q ∉ a := by simpa using h
    simp [Ne.symm hx, ih ha]

/-- Each is there once. -/
theorem each_once {r : Rules} {q : Nat} {s : State} (h : Reachable r q s) : s.queue.Nodup := by
  induction h with
  | init => simp
  | step _ st ih => cases st <;> simp only [State.to] at * <;> grind [List.nodup_append, List.nodup_cons]

/-- How many stand before `q`. -/
def before (q : Nat) (s : State) : Nat := (s.queue.takeWhile (· != q)).length

/-- With each step `q` stays where it is, or gets nearer to the front, or is begun; unless something is put before it (that's only what's more urgent). -/
theorem it_comes_nearer {r : Rules} {q : Nat} {s s' : State} (h : Reachable r q s) (st : Step r q s s') :
    q ∉ s'.queue ∨ before q s' ≤ before q s ∨ ∃ x a b, s.queue = a ++ b ∧ s'.queue = a ++ x :: b ∧ q ∈ b := by
  cases st with
  | puts x a b e new =>
    by_cases ha : q ∈ a
    · refine .inr (.inl (Nat.le_of_eq ?_))
      simp only [before, e]
      rw [takeWhile_of_mem ha, takeWhile_of_mem ha]
    · by_cases hb : q ∈ b
      · exact .inr (.inr ⟨x, a, b, e, rfl, hb⟩)
      · by_cases hx : x = q
        · -- (it begins to wait with this step, behind what's there)
          subst hx
          exact .inr (.inl (by simp [before, e, takeWhile_of_not_mem ha]))
        · exact .inl (by simp [ha, hb, Ne.symm hx])
  | takes t x rest ht e =>
    have once := each_once h
    rw [e] at once
    by_cases hx : x = q
    · subst hx
      exact .inl (List.nodup_cons.mp once).1
    · exact .inr (.inl (by simp [before, e, hx]))
  | _ => exact .inr (.inl (Nat.le_refl _))

/-- And if one is taken, it's `q`, or `q` is one nearer. -/
theorem one_nearer {q : Nat} {s s' : State} {x : Nat} (e : s.queue = x :: s'.queue) : x = q ∨ before q s' + 1 = before q s := by
  by_cases h : x = q
  · exact .inl h
  · exact .inr (by simp [before, e, h])

namespace Controls

/-- For each `n` there's a run in which `0` waits and thread 1 has begun `n` items of help since. -/
def NeverEnds (r : Rules) : Prop := ∀ n, ∃ s, Reachable r 0 s ∧ 0 ∈ s.queue ∧ s.since 1 = n

/-- Where a thread helps as long as there's anything to help with, and only then takes what waits. (Today's order, for what isn't more urgent.) -/
theorem helping_comes_first : NeverEnds { waitsFirst := false } := by
  suffices h : ∀ n, ∃ s, Reachable { waitsFirst := false } 0 s ∧ s.queue = [0] ∧ s.pc 1 = .looks ∧ s.since 1 = n from fun n =>
    let ⟨s, r, q, _, e⟩ := h n; ⟨s, r, by simp [q], e⟩
  intro n
  induction n with
  | zero =>
    have h := Reachable.init (r := { waitsFirst := false }) (q := 0)
    have h := h.step (.puts 0 [] [] rfl (by simp))
    have h := h.step (.comes 1 rfl)
    exact ⟨_, h, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s, h, q, p, e⟩ := ih
    have h := h.step (.seesNone 1 p (by simp))
    have h := h.step (.begins 1 (by simp [State.to]))
    have h := h.step (.ends 1 (by simp [State.to]))
    have h := h.step (.leaves 1 (by simp [State.to]))
    exact ⟨_, h, by simp [State.to, q], by simp [State.to], by simp [State.to, e]⟩

/-- Where one who helps goes on as long as there are items. -/
theorem who_helps_does_not_leave : NeverEnds { leaves := false } := by
  suffices h : ∀ n, ∃ s, Reachable { leaves := false } 0 s ∧ s.queue = [0] ∧ s.pc 1 = .seesNone ∧ s.since 1 = n from fun n =>
    let ⟨s, r, q, _, e⟩ := h n; ⟨s, r, by simp [q], e⟩
  intro n
  induction n with
  | zero =>
    have h := Reachable.init (r := { leaves := false }) (q := 0)
    have h := h.step (.comes 1 rfl)
    have h := h.step (.seesNone 1 rfl fun _ => rfl)
    have h := h.step (.puts 0 [] [] rfl (by simp [State.to]))
    exact ⟨_, h, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s, h, q, p, e⟩ := ih
    have h := h.step (.begins 1 p)
    have h := h.step (.ends 1 (by simp [State.to]))
    have h := h.step (.goesOn 1 (by simp [State.to]) (by simp))
    exact ⟨_, h, by simp [State.to, q], by simp [State.to], by simp [State.to, e]⟩

end Controls

#print axioms one_more_at_most
#print axioms who_looks_takes_one_that_waits
#print axioms it_comes_nearer
#print axioms one_nearer
#print axioms Controls.helping_comes_first
#print axioms Controls.who_helps_does_not_leave

end WhatNobodyIsAtGetsItsTurn

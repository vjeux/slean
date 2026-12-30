/-!
# Who looks whether something was put off waits for nobody who looks (`engines/slean-kernel/src/nbe/run.rs`, spec 014 FR28)

A check of many declarations puts one off where the run holds too much memory, and lists it. Each thread looks for one there before it takes the next
declaration of the file. Nearly always there's none, and with many small declarations the threads stood in line at the list's one lock. So a thread looks first,
beside all others who look (`RwLock::read`), and asks for the list alone (`RwLock::write`) only where it has seen something.

Between the look and the taking others can take, or put off, what they like. What has to hold all the same, for any number of threads and any order of their steps:

* `as_with_one_lock`: whatever a thread hears, it could have heard with one lock around both, at one moment: when it looked and found none, or when it had the
  list alone. So each run is one that there was before.
* `nobody_is_left`: when all threads have ended, nothing is put off any more. Whoever puts one off looks again himself, and nobody ends before he has seen none.

## What a step is

One operation at the list, by the lock that it's done under: std's `RwLock` lets nobody write while somebody reads or writes, so these come one after another.
What a thread takes goes by the room that there is and by what was found wrong meanwhile. That can be anything here (`Takes`), but of nothing it takes nothing.

| here | in the code | as read |
|---|---|---|
| `Step.none`, `Step.some`, `Step.ends`: a look | `engines/slean-kernel/src/nbe/run.rs` `Run::has_put_off` | `6fa0c925` |
| `Step.takes`, behind a look that found something | `engines/slean-kernel/src/nbe/run.rs` `Run::take_put_off` | `29491b48` |
| `Takes` | `engines/slean-kernel/src/nbe/heavy.rs` `take_put_off` | `5acab927` |
| `Step.ends`: whoever has no other work and sees none | `engines/slean-kernel/src/nbe/run.rs` `Run::take` | `8c25e87d` |
| `Step.puts`: whoever does looks again | `engines/slean-kernel/src/nbe/run.rs` `Run::work` | `9fdce29c` |

Not here: that a thread which sees something and gets nothing (there's no room) comes again. It sleeps for 20 ms and looks again (`Run::take`), as before.
-/

namespace LooksBeforeItTakes

variable {D : Type}

/-- Where a thread is. -/
inductive Pc where
  /-- It has work, or looks for some. -/
  | works
  /-- It has seen that something is put off, and wants the list alone. -/
  | wants
  | ended

/-- What's put off, and where each thread is. -/
structure State (D : Type) where
  off : List D
  pc : Nat → Pc

def State.at_ (s : State D) (t : Nat) (p : Pc) : State D := { s with pc := fun u => if u = t then p else s.pc u }

/-- What a thread that has the list alone can take of it, and what's left there. -/
structure Takes (D : Type) where
  can : List D → Option D → List D → Prop
  /-- Of nothing nobody takes anything. -/
  nothing : ∀ {d l}, can [] d l → d = none ∧ l = []

/-- A step of the thread `t`, and what it hears by it: whether it has something to check again. -/
inductive Step (T : Takes D) : State D → Nat → Option (Option D) → State D → Prop
  /-- It looks, and there's none. -/
  | none {s t} : s.pc t = .works → s.off = [] → Step T s t (some none) s
  /-- It looks, and there's something. -/
  | some {s t} : s.pc t = .works → s.off ≠ [] → Step T s t none (s.at_ t .wants)
  /-- It has the list alone. -/
  | takes {s t d l} : s.pc t = .wants → T.can s.off d l → Step T s t (Option.some d) ({ s with off := l }.at_ t .works)
  /-- What it was checking is put off. -/
  | puts {s t} (d : D) : s.pc t = .works → Step T s t none { s with off := d :: s.off }
  /-- It has no other work, looks, and there's none. -/
  | ends {s t} : s.pc t = .works → s.off = [] → Step T s t none (s.at_ t .ended)

/-- The same with one lock around the look and the taking, as it was. -/
inductive Before (T : Takes D) : State D → Nat → Option (Option D) → State D → Prop
  | none {s t} : s.pc t = .works → s.off = [] → Before T s t (some none) s
  | takes {s t d l} : s.pc t = .works → s.off ≠ [] → T.can s.off d l → Before T s t (some d) { s with off := l }
  | puts {s t} (d : D) : s.pc t = .works → Before T s t none { s with off := d :: s.off }
  | ends {s t} : s.pc t = .works → s.off = [] → Before T s t none (s.at_ t .ended)

/-- A thread that has only looked has done nothing yet that anybody could see. -/
def Pc.seen : Pc → Pc
  | .wants => .works
  | p => p

def State.seen (s : State D) : State D := { s with pc := fun t => (s.pc t).seen }

theorem seen_at (s : State D) (t : Nat) (p : Pc) : (s.at_ t p).seen = s.seen.at_ t p.seen := by
  simp only [State.at_, State.seen, State.mk.injEq, true_and]
  funext u
  by_cases h : u = t <;> simp [h]

theorem at_same (s : State D) (t : Nat) {p : Pc} (h : s.pc t = p) : s.at_ t p = s := by
  cases s with | mk off pc =>
  simp only [State.at_, State.mk.injEq, true_and]
  funext u
  by_cases e : u = t
  · subst e; simpa using h.symm
  · simp [e]

/-- **Each step is one of those with one lock, or nobody sees anything of it.** -/
theorem as_with_one_lock {T : Takes D} {s s' : State D} {t : Nat} {hears : Option (Option D)} (h : Step T s t hears s') :
    Before T s.seen t hears s'.seen ∨ (hears = none ∧ s'.seen = s.seen) := by
  cases h with
  | none w e => exact .inl (.none (by simp [State.seen, Pc.seen, w]) e)
  | some w _ =>
    refine .inr ⟨rfl, ?_⟩
    rw [seen_at]
    exact at_same _ _ (by simp [State.seen, Pc.seen, w])
  | takes w can =>
    rename_i d l
    have w' : s.seen.pc t = .works := by simp [State.seen, Pc.seen, w]
    have same : ({ s with off := l }.at_ t Pc.works).seen = { s.seen with off := l } := by
      rw [seen_at]
      exact at_same _ _ w'
    rw [same]
    by_cases e : s.off = []
    · obtain ⟨rfl, rfl⟩ := T.nothing (e ▸ can)
      have : ({ s.seen with off := [] } : State D) = s.seen := by simp [State.seen, e]
      rw [this]
      exact .inl (.none w' e)
    · exact .inl (.takes w' e can)
  | puts d w => exact .inl (.puts d (by simp [State.seen, Pc.seen, w]))
  | ends w e =>
    rw [seen_at]
    exact .inl (.ends (by simp [State.seen, Pc.seen, w]) e)

/-- A run of `n` threads, from a list with nothing in it. -/
inductive Run (T : Takes D) (n : Nat) : State D → Prop
  | begins : Run T n ⟨[], fun _ => .works⟩
  | step {s s' t hears} : Run T n s → t < n → Step T s t hears s' → Run T n s'

/-- Where something is put off, somebody hasn't ended. -/
theorem somebody_looks_again {T : Takes D} {n : Nat} {s : State D} (r : Run T n s) (h : s.off ≠ []) : ∃ t, t < n ∧ s.pc t ≠ .ended := by
  induction r with
  | begins => exact absurd rfl h
  | @step s s' t _ _ lt st ih =>
    cases st with
    | none _ _ => exact ih h
    | some w _ => exact ⟨t, lt, by simp [State.at_]⟩
    | takes _ _ => exact ⟨t, lt, by simp [State.at_]⟩
    | puts _ w => exact ⟨t, lt, by simp [w]⟩
    | ends _ e => exact absurd e h

/-- **When all threads have ended, nothing is put off any more.** -/
theorem nobody_is_left {T : Takes D} {n : Nat} {s : State D} (r : Run T n s) (all : ∀ t, t < n → s.pc t = .ended) : s.off = [] :=
  Classical.byContradiction fun h => let ⟨t, lt, no⟩ := somebody_looks_again r h; no (all t lt)

/-- As in `Step`, but whoever puts one off ends without another look. -/
inductive Careless (T : Takes D) : State D → Nat → State D → Prop
  | step {s t hears s'} : Step T s t hears s' → Careless T s t s'
  | leaves {s t} (d : D) : s.pc t = .works → Careless T s t ({ s with off := d :: s.off }.at_ t .ended)

/-- **Control.** Then all threads end, and one is left that nobody checks. -/
theorem who_does_not_look_again (T : Takes D) (d : D) :
    ∃ s, Careless T ⟨[], fun _ => .works⟩ 0 s ∧ (∀ t, t < 1 → s.pc t = .ended) ∧ s.off = [d] :=
  ⟨_, .leaves d rfl, fun t h => by simp [State.at_, Nat.lt_one_iff.mp h], rfl⟩

#print axioms as_with_one_lock
#print axioms somebody_looks_again
#print axioms nobody_is_left
#print axioms who_does_not_look_again

end LooksBeforeItTakes

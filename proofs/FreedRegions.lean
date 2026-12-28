/-!
# Nobody reads what a program has freed (`engines/slean-base/src/regions.rs`, spec 003 FR17)

A program frees a region (`CompactedRegion.free`), and may write over its file or empty it once that call returns. What slean keeps of Lean's
objects past the call that made it may lie there. So a free counts itself, and then takes every lock once. Whoever reads such a value, or lets go
of it, which reads its count, holds the lock of his thread meanwhile, and asks for the count once he has it: only where nothing was freed since
the value was kept does he read.

This file proves, for any number of threads, locks and frees, for any thread's lock and any order of the steps: **while somebody reads a value, no
free that came after it was kept has returned** (`nobody_reads_what_is_gone`). So how many locks there are, and which one is a thread's, makes no
difference to that; it says how often two threads write one word.

The steps of all threads come in some order here. In the code, whoever gets a lock after a free had it sees what the free did before that: the
count, too.

Not here: that a free ends. It waits for those who read, and these wait for nobody: none of a program's code runs there (FR17, `is_read`). So no
free begins on a thread that reads, either; `count_freed` would wait for itself there, and returns at once.

| here | in the code | as read |
|---|---|---|
| `Step.counts`, `Step.passes`, `Step.returns` | `engines/slean-base/src/regions.rs` `count_freed` | `718211d6` |
| `Step.takes`, `Step.asks`, `Step.gives_back`; the lock is waited for | `engines/slean-base/src/regions.rs` `reading` | `7b3de86c` |
| the same; where the lock isn't free, the value is forgotten | `engines/slean-base/src/regions.rs` `letting_go` | `02d27432` |
| the lock is held as long as the value is read | `engines/slean-base/src/regions.rs` `holding` | `5cd77ae4` |
| `count`, asked for by who has the lock | `engines/slean-base/src/regions.rs` `generation` | `e3d1351b` |
-/

namespace FreedRegions

/-- What a thread is doing that reads kept values. -/
inductive Reader where
  | out
  /-- It has its lock, and hasn't asked for the count yet. -/
  | inside
  /-- It reads values that were kept when the count was `since`, which it still was when first asked for. (Of one that it asks for later, still
  with its lock, the count is no lower, so what's said of `since` is said of that, too.) -/
  | reads (since : Nat)

/-- A free under way: its number, and which locks it has had. -/
structure Free where
  number : Nat
  had : Nat → Bool

structure State where
  /-- How many frees have counted themselves (`FREED`). -/
  count : Nat
  reader : Nat → Reader
  /-- The frees under way, by their threads. -/
  free : Nat → Option Free
  /-- The numbers of those that have returned. -/
  returned : Nat → Prop

def update (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

@[simp] theorem update_same (f : Nat → α) (i : Nat) (a : α) : update f i a i = a := by simp [update]
theorem update_other (f : Nat → α) {i j : Nat} (a : α) (h : j ≠ i) : update f i a j = f j := by simp [update, h]

/-- The lock of each thread that reads is `lock t`, one of the first `locks`. -/
inductive Step (locks : Nat) (lock : Nat → Nat) : State → State → Prop where
  /-- A thread that reads nothing gets its lock. (No free has it: each has a lock for the moment of `passes` alone.) -/
  | takes (s : State) (t : Nat) (h : s.reader t = .out) : Step locks lock s { s with reader := update s.reader t .inside }
  /-- It asks for the count, which is what it was when the value was kept. -/
  | asks (s : State) (t : Nat) (h : s.reader t = .inside) : Step locks lock s { s with reader := update s.reader t (.reads s.count) }
  /-- It gives its lock back, having read, or not where the count was another. -/
  | gives_back (s : State) (t : Nat) : Step locks lock s { s with reader := update s.reader t .out }
  /-- A free counts itself. -/
  | counts (s : State) (f : Nat) (h : s.free f = none) :
      Step locks lock s { s with count := s.count + 1, free := update s.free f (some ⟨s.count + 1, fun _ => false⟩) }
  /-- It gets lock `l`, which no reader has at that moment, and gives it back. -/
  | passes (s : State) (f l : Nat) (F : Free) (h : s.free f = some F) (nobody : ∀ t, lock t = l → s.reader t = .out) :
      Step locks lock s { s with free := update s.free f (some { F with had := update F.had l true }) }
  /-- It has had them all, and returns: the program may write over the file. -/
  | returns (s : State) (f : Nat) (F : Free) (h : s.free f = some F) (all : ∀ l, l < locks → F.had l = true) :
      Step locks lock s { s with free := update s.free f none, returned := fun n => n = F.number ∨ s.returned n }

inductive Reachable (locks : Nat) (lock : Nat → Nat) : State → Prop where
  | start : Reachable locks lock ⟨0, fun _ => .out, fun _ => none, fun _ => False⟩
  | step {s s' : State} (h : Reachable locks lock s) (h' : Step locks lock s s') : Reachable locks lock s'

/-- What holds at each moment: a free that has had a reader's lock, or has returned, isn't younger than what that one reads. -/
structure Good (lock : Nat → Nat) (s : State) : Prop where
  under_way : ∀ f F, s.free f = some F → F.number ≤ s.count
  passed : ∀ f F t since, s.free f = some F → s.reader t = .reads since → F.had (lock t) = true → F.number ≤ since
  gone : ∀ n t since, s.returned n → s.reader t = .reads since → n ≤ since
  counted : ∀ n, s.returned n → n ≤ s.count

theorem good_step {locks : Nat} {lock : Nat → Nat} (own : ∀ t, lock t < locks) {s s' : State} (g : Good lock s)
    (h : Step locks lock s s') : Good lock s' := by
  obtain ⟨under_way, passed, gone, counted⟩ := g
  cases h with
  | takes t h =>
    refine ⟨under_way, fun f F t' since hf hr => ?_, fun n t' since hn hr => ?_, counted⟩ <;> by_cases e : t' = t
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact passed f F t' since hf hr
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact gone n t' since hn hr
  | asks t h =>
    refine ⟨under_way, fun f F t' since hf hr => ?_, fun n t' since hn hr => ?_, counted⟩ <;> by_cases e : t' = t
    · subst e; simp at hr; subst hr; exact fun _ => under_way f F hf
    · simp only [update_other _ _ e] at hr; exact passed f F t' since hf hr
    · subst e; simp at hr; subst hr; exact counted n hn
    · simp only [update_other _ _ e] at hr; exact gone n t' since hn hr
  | gives_back t =>
    refine ⟨under_way, fun f F t' since hf hr => ?_, fun n t' since hn hr => ?_, counted⟩ <;> by_cases e : t' = t
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact passed f F t' since hf hr
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact gone n t' since hn hr
  | counts f h =>
    refine ⟨fun f' F hf => ?_, fun f' F t since hf hr had => ?_, gone, fun n hn => Nat.le_succ_of_le (counted n hn)⟩ <;>
      by_cases e : f' = f
    · subst e; simp only [update_same, Option.some.injEq] at hf; subst hf; exact Nat.le_refl _
    · simp only [update_other _ _ e] at hf; exact Nat.le_succ_of_le (under_way f' F hf)
    · subst e; simp at hf; subst hf; simp at had
    · simp only [update_other _ _ e] at hf; exact passed f' F t since hf hr had
  | passes f l F h nobody =>
    refine ⟨fun f' F' hf => ?_, fun f' F' t since hf hr had => ?_, gone, counted⟩ <;> by_cases e : f' = f
    · subst e; simp at hf; subst hf; exact under_way f' F h
    · simp only [update_other _ _ e] at hf; exact under_way f' F' hf
    · subst e; simp at hf; subst hf
      by_cases e' : lock t = l
      · rw [nobody t e'] at hr; cases hr
      · exact passed f' F t since h hr (by rw [← had]; exact (update_other F.had true e').symm)
    · simp only [update_other _ _ e] at hf; exact passed f' F' t since hf hr had
  | returns f F h all =>
    refine ⟨fun f' F' hf => ?_, fun f' F' t since hf hr had => ?_, fun n t since hn hr => ?_, fun n hn => ?_⟩
    · by_cases e : f' = f
      · subst e; simp at hf
      · simp only [update_other _ _ e] at hf; exact under_way f' F' hf
    · by_cases e : f' = f
      · subst e; simp at hf
      · simp only [update_other _ _ e] at hf; exact passed f' F' t since hf hr had
    · rcases hn with rfl | hn
      · exact passed f F t since h hr (all _ (own t))
      · exact gone n t since hn hr
    · rcases hn with rfl | hn
      · exact under_way f F h
      · exact counted n hn

theorem good {locks : Nat} {lock : Nat → Nat} (own : ∀ t, lock t < locks) {s : State} (h : Reachable locks lock s) : Good lock s := by
  induction h with
  | start => exact ⟨by simp, by simp, by simp, by simp⟩
  | step _ h ih => exact good_step own ih h

/-- Whoever reads a value that was kept when `since` regions had been freed reads it before any later free returns: of what has returned, all
came before the value was kept. -/
theorem nobody_reads_what_is_gone {locks : Nat} {lock : Nat → Nat} (own : ∀ t, lock t < locks) {s : State} (h : Reachable locks lock s)
    {t since n : Nat} (reads : s.reader t = .reads since) (returned : s.returned n) : n ≤ since :=
  (good own h).gone n t since returned reads

end FreedRegions

#print axioms FreedRegions.nobody_reads_what_is_gone

/-!
# Nobody reads what a program has freed (`engines/slean-base/src/regions.rs`, spec 003 FR17)

A program frees a region (`CompactedRegion.free`), and may write over its file or empty it once that call returns. What slean keeps of Lean's
objects past the call that made it may lie there. So a free counts itself, looks at the list of the threads' locks, and then takes each of them
once. Whoever reads such a value, or lets go of it, which reads its count, holds the lock of his thread meanwhile, and asks for the count once he
has it: only where nothing was freed since the value was kept does he read.

This file proves, for any number of threads and frees and any order of the steps:

- **While somebody reads a value, no free that came after it was kept has returned** (`nobody_reads_what_is_gone`). A thread gets its lock when it
  first asks for one: one that nobody has, or a new one, which may be behind a free's look at the list. Then the thread asks for the count behind it,
  too, and finds that free counted.
- **Whoever begins to read waits for nobody who reads** (`begins_at_once`): no two threads have one lock at a time (`alone`), so a free that waits
  at a lock waits for its one owner, who reads already. Were a lock two threads', the second would wait for a free that waits for the first; and the
  first may be waiting for something that the second has.

The steps of all threads come in some order here. In the code, whoever gets a lock after a free had it sees what the free did before that: the
count, too. So does whoever gets a new one, from the list, after the free looked there.

Not here: that a free ends. It waits for those who read; none of a program's code runs there (FR17, `is_read`), and what they wait for is had by
others who end, as they may begin to read. No free begins on a thread that reads, either; `count_freed` would wait for itself there, and returns at
once.

| here | in the code | as read |
|---|---|---|
| `Step.counts`, `Step.looks`, `Step.passes`, `Step.returns` | `engines/slean-base/src/regions.rs` `count_freed` | `b1c47748` |
| `Step.gets`: from the list, under its lock | `engines/slean-base/src/regions.rs` `Own::new` | `81832fa1` |
| `Step.leaves` | `engines/slean-base/src/regions.rs` `Own::drop` | `8d57d177` |
| whose lock a thread takes: its own, or where it has given that back, one for this time alone | `engines/slean-base/src/regions.rs` `with_mine` | `5dcb1ac8` |
| `Step.takes`, `Step.asks`, `Step.gives_back`; the lock is waited for | `engines/slean-base/src/regions.rs` `reading` | `c118d00c` |
| the same; where the lock isn't free, the value is forgotten | `engines/slean-base/src/regions.rs` `letting_go` | `a31fadd2` |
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

/-- A free under way: its number, how many locks there were when it looked at the list, once it did, and which of them it has had. -/
structure Free where
  number : Nat
  saw : Option Nat
  had : Nat → Bool

structure State where
  /-- How many frees have counted themselves (`FREED`). -/
  count : Nat
  /-- How many locks there are, which have the numbers below (`LOCKS.all`). -/
  made : Nat
  /-- The lock that each thread has (`MINE`), if it has one. -/
  mine : Nat → Option Nat
  reader : Nat → Reader
  /-- The frees under way, by their threads. -/
  free : Nat → Option Free
  /-- The numbers of those that have returned. -/
  returned : Nat → Prop

def update (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

@[simp] theorem update_same (f : Nat → α) (i : Nat) (a : α) : update f i a i = a := by simp [update]
theorem update_other (f : Nat → α) {i j : Nat} (a : α) (h : j ≠ i) : update f i a j = f j := by simp [update, h]

inductive Step : State → State → Prop where
  /-- A thread gets a lock that nobody has, or the next new one. -/
  | gets (s : State) (t l : Nat) (h : s.mine t = none) (nobodys : ∀ t', s.mine t' ≠ some l) (there : l ≤ s.made) :
      Step s { s with mine := update s.mine t (some l), made := max s.made (l + 1) }
  /-- A thread that reads nothing gives its lock back to the list: it ends. -/
  | leaves (s : State) (t : Nat) (h : s.reader t = .out) : Step s { s with mine := update s.mine t none }
  /-- A thread that reads nothing holds its lock now. (No free has it: each has a lock for the moment of `passes` alone.) -/
  | takes (s : State) (t l : Nat) (h : s.reader t = .out) (own : s.mine t = some l) :
      Step s { s with reader := update s.reader t .inside }
  /-- It asks for the count, which is what it was when the value was kept. -/
  | asks (s : State) (t : Nat) (h : s.reader t = .inside) : Step s { s with reader := update s.reader t (.reads s.count) }
  /-- It holds its lock no more, having read, or not where the count was another. -/
  | gives_back (s : State) (t : Nat) : Step s { s with reader := update s.reader t .out }
  /-- A free counts itself. -/
  | counts (s : State) (f : Nat) (h : s.free f = none) :
      Step s { s with count := s.count + 1, free := update s.free f (some ⟨s.count + 1, none, fun _ => false⟩) }
  /-- It looks at the list. -/
  | looks (s : State) (f : Nat) (F : Free) (h : s.free f = some F) :
      Step s { s with free := update s.free f (some { F with saw := some s.made }) }
  /-- It gets lock `l`, whose owner doesn't read at that moment, and gives it back. -/
  | passes (s : State) (f l : Nat) (F : Free) (h : s.free f = some F) (nobody : ∀ t, s.mine t = some l → s.reader t = .out) :
      Step s { s with free := update s.free f (some { F with had := update F.had l true }) }
  /-- It has had all that it saw, and returns: the program may write over the file. -/
  | returns (s : State) (f m : Nat) (F : Free) (h : s.free f = some F) (saw : F.saw = some m) (all : ∀ l, l < m → F.had l = true) :
      Step s { s with free := update s.free f none, returned := fun n => n = F.number ∨ s.returned n }

inductive Reachable : State → Prop where
  | start : Reachable ⟨0, 0, fun _ => none, fun _ => .out, fun _ => none, fun _ => False⟩
  | step {s s' : State} (h : Reachable s) (h' : Step s s') : Reachable s'

/-- What holds at each moment: a free that has had a reader's lock, or that looked before the lock was made, or that has returned, isn't younger than
what that one reads. And each lock is one thread's. -/
structure Good (s : State) : Prop where
  under_way : ∀ f F, s.free f = some F → F.number ≤ s.count
  passed : ∀ f F t l since, s.free f = some F → s.reader t = .reads since → s.mine t = some l → F.had l = true → F.number ≤ since
  late : ∀ f F t l since m, s.free f = some F → s.reader t = .reads since → s.mine t = some l → F.saw = some m → m ≤ l → F.number ≤ since
  gone : ∀ n t since, s.returned n → s.reader t = .reads since → n ≤ since
  counted : ∀ n, s.returned n → n ≤ s.count
  there : ∀ t l, s.mine t = some l → l < s.made
  owns : ∀ t, s.mine t = none → s.reader t = .out
  alone : ∀ t t' l, s.mine t = some l → s.mine t' = some l → t = t'

theorem good_step {s s' : State} (g : Good s) (h : Step s s') : Good s' := by
  obtain ⟨under_way, passed, late, gone, counted, there, owns, alone⟩ := g
  cases h with
  | gets t l h nobodys below =>
    have out := owns t h
    refine ⟨under_way, fun f F t' l' since hf hr hm => ?_, fun f F t' l' since m hf hr hm => ?_, gone, counted, fun t' l' hm => ?_,
      fun t' hm => ?_, fun t₁ t₂ l' h₁ h₂ => ?_⟩
    · by_cases e : t' = t
      · subst e; simp [out] at hr
      · simp only [update_other _ _ e] at hm; exact passed f F t' l' since hf hr hm
    · by_cases e : t' = t
      · subst e; simp [out] at hr
      · simp only [update_other _ _ e] at hm; exact late f F t' l' since m hf hr hm
    · by_cases e : t' = t
      · subst e; simp at hm; subst hm; simp only; omega
      · simp only [update_other _ _ e] at hm; have := there t' l' hm; simp only; omega
    · by_cases e : t' = t
      · subst e; simp at hm
      · simp only [update_other _ _ e] at hm; exact owns t' hm
    · by_cases e₁ : t₁ = t <;> by_cases e₂ : t₂ = t
      · exact e₁.trans e₂.symm
      · subst e₁; simp at h₁; subst h₁; simp only [update_other _ _ e₂] at h₂; exact absurd h₂ (nobodys t₂)
      · subst e₂; simp at h₂; subst h₂; simp only [update_other _ _ e₁] at h₁; exact absurd h₁ (nobodys t₁)
      · simp only [update_other _ _ e₁] at h₁; simp only [update_other _ _ e₂] at h₂; exact alone t₁ t₂ l' h₁ h₂
  | leaves t h =>
    have old : ∀ t' l', update s.mine t none t' = some l' → s.mine t' = some l' := fun t' l' hm => by
      by_cases e : t' = t
      · subst e; simp at hm
      · simpa only [update_other _ _ e] using hm
    refine ⟨under_way, fun f F t' l' since hf hr hm => passed f F t' l' since hf hr (old t' l' hm),
      fun f F t' l' since m hf hr hm => late f F t' l' since m hf hr (old t' l' hm), gone, counted, fun t' l' hm => there t' l' (old t' l' hm),
      fun t' hm => ?_, fun t₁ t₂ l' h₁ h₂ => alone t₁ t₂ l' (old t₁ l' h₁) (old t₂ l' h₂)⟩
    by_cases e : t' = t
    · subst e; exact h
    · simp only [update_other _ _ e] at hm; exact owns t' hm
  | takes t l h own =>
    refine ⟨under_way, fun f F t' l' since hf hr => ?_, fun f F t' l' since m hf hr => ?_, fun n t' since hn hr => ?_, counted, there,
      fun t' hm => ?_, alone⟩ <;> by_cases e : t' = t
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact passed f F t' l' since hf hr
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact late f F t' l' since m hf hr
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact gone n t' since hn hr
    · subst e; simp only at hm; rw [own] at hm; cases hm
    · simp only [update_other _ _ e]; exact owns t' hm
  | asks t h =>
    refine ⟨under_way, fun f F t' l' since hf hr => ?_, fun f F t' l' since m hf hr => ?_, fun n t' since hn hr => ?_, counted, there,
      fun t' hm => ?_, alone⟩ <;> by_cases e : t' = t
    · subst e; simp at hr; subst hr; exact fun _ _ => under_way f F hf
    · simp only [update_other _ _ e] at hr; exact passed f F t' l' since hf hr
    · subst e; simp at hr; subst hr; exact fun _ _ _ => under_way f F hf
    · simp only [update_other _ _ e] at hr; exact late f F t' l' since m hf hr
    · subst e; simp at hr; subst hr; exact counted n hn
    · simp only [update_other _ _ e] at hr; exact gone n t' since hn hr
    · subst e; have := owns t' hm; rw [h] at this; cases this
    · simp only [update_other _ _ e]; exact owns t' hm
  | gives_back t =>
    refine ⟨under_way, fun f F t' l' since hf hr => ?_, fun f F t' l' since m hf hr => ?_, fun n t' since hn hr => ?_, counted, there,
      fun t' hm => ?_, alone⟩ <;> by_cases e : t' = t
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact passed f F t' l' since hf hr
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact late f F t' l' since m hf hr
    · subst e; simp at hr
    · simp only [update_other _ _ e] at hr; exact gone n t' since hn hr
    · subst e; simp
    · simp only [update_other _ _ e]; exact owns t' hm
  | counts f h =>
    refine ⟨fun f' F hf => ?_, fun f' F t l since hf hr hm had => ?_, fun f' F t l since m hf hr hm saw => ?_, gone,
      fun n hn => Nat.le_succ_of_le (counted n hn), there, owns, alone⟩ <;> by_cases e : f' = f
    · subst e; simp only [update_same, Option.some.injEq] at hf; subst hf; exact Nat.le_refl _
    · simp only [update_other _ _ e] at hf; exact Nat.le_succ_of_le (under_way f' F hf)
    · subst e; simp at hf; subst hf; simp at had
    · simp only [update_other _ _ e] at hf; exact passed f' F t l since hf hr hm had
    · subst e; simp at hf; subst hf; simp at saw
    · simp only [update_other _ _ e] at hf; exact late f' F t l since m hf hr hm saw
  | looks f F h =>
    refine ⟨fun f' F' hf => ?_, fun f' F' t l since hf hr hm had => ?_, fun f' F' t l since m hf hr hm saw below => ?_, gone, counted, there, owns,
      alone⟩ <;> by_cases e : f' = f
    · subst e; simp at hf; subst hf; exact under_way f' F h
    · simp only [update_other _ _ e] at hf; exact under_way f' F' hf
    · subst e; simp at hf; subst hf; exact passed f' F t l since h hr hm had
    · simp only [update_other _ _ e] at hf; exact passed f' F' t l since hf hr hm had
    · subst e; simp at hf; subst hf; simp at saw; subst saw; exact absurd (there t l hm) (Nat.not_lt.mpr below)
    · simp only [update_other _ _ e] at hf; exact late f' F' t l since m hf hr hm saw below
  | passes f l F h nobody =>
    refine ⟨fun f' F' hf => ?_, fun f' F' t l' since hf hr hm had => ?_, fun f' F' t l' since m hf hr hm saw below => ?_, gone, counted, there, owns,
      alone⟩ <;> by_cases e : f' = f
    · subst e; simp at hf; subst hf; exact under_way f' F h
    · simp only [update_other _ _ e] at hf; exact under_way f' F' hf
    · subst e; simp at hf; subst hf
      by_cases e' : l' = l
      · subst e'; rw [nobody t hm] at hr; cases hr
      · exact passed f' F t l' since h hr hm (by rw [← had]; exact (update_other F.had true e').symm)
    · simp only [update_other _ _ e] at hf; exact passed f' F' t l' since hf hr hm had
    · subst e; simp at hf; subst hf; exact late f' F t l' since m h hr hm saw below
    · simp only [update_other _ _ e] at hf; exact late f' F' t l' since m hf hr hm saw below
  | returns f m F h saw all =>
    refine ⟨fun f' F' hf => ?_, fun f' F' t l since hf hr hm had => ?_, fun f' F' t l since m' hf hr hm saw' below => ?_,
      fun n t since hn hr => ?_, fun n hn => ?_, there, owns, alone⟩
    · by_cases e : f' = f
      · subst e; simp at hf
      · simp only [update_other _ _ e] at hf; exact under_way f' F' hf
    · by_cases e : f' = f
      · subst e; simp at hf
      · simp only [update_other _ _ e] at hf; exact passed f' F' t l since hf hr hm had
    · by_cases e : f' = f
      · subst e; simp at hf
      · simp only [update_other _ _ e] at hf; exact late f' F' t l since m' hf hr hm saw' below
    · rcases hn with rfl | hn
      · cases hm : s.mine t with
        | none => simp only at hr; rw [owns t hm] at hr; cases hr
        | some l =>
          rcases Nat.lt_or_ge l m with below | below
          · exact passed f F t l since h hr hm (all l below)
          · exact late f F t l since m h hr hm saw below
      · exact gone n t since hn hr
    · rcases hn with rfl | hn
      · exact under_way f F h
      · exact counted n hn

theorem good {s : State} (h : Reachable s) : Good s := by
  induction h with
  | start => constructor <;> simp
  | step _ h ih => exact good_step ih h

/-- Whoever reads a value that was kept when `since` regions had been freed reads it before any later free returns: of what has returned, all
came before the value was kept. -/
theorem nobody_reads_what_is_gone {s : State} (h : Reachable s) {t since n : Nat} (reads : s.reader t = .reads since) (returned : s.returned n) :
    n ≤ since :=
  (good h).gone n t since returned reads

/-- No two threads have one lock. -/
theorem alone {s : State} (h : Reachable s) {t t' l : Nat} (mine : s.mine t = some l) (its : s.mine t' = some l) : t = t' :=
  (good h).alone t t' l mine its

/-- A free that's at the lock of a thread that doesn't read passes it, whoever else reads: that's what `Step.passes` asks for. So a thread that begins to
read waits for no free that waits. -/
theorem begins_at_once {s : State} (h : Reachable s) {t l : Nat} (mine : s.mine t = some l) (out : s.reader t = .out) :
    ∀ t', s.mine t' = some l → s.reader t' = .out :=
  fun _ its => alone h mine its ▸ out

end FreedRegions

#print axioms FreedRegions.nobody_reads_what_is_gone
#print axioms FreedRegions.begins_at_once

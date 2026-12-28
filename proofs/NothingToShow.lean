/-!
# A program that shows how files differ, where none does (`ports/slean-lake/src/plan/git.rs`, spec 031 FR107)

A `lake build` with nothing to do prints what the last one printed, if everything that one went by is as it was. Lake asks `git diff --exit-code HEAD` about
each dependency. What git says depends on `HEAD`, the index, the configuration, the attributes and the tracked files, and each of these is a file whose
stamp is kept. It can depend on more: a user may name a program that shows how two versions of a file differ (`diff.external`, a driver's `command` or
`textconv`), and what this one says no stamp tells. So a run with such a setting was never kept. Now it is, where no tracked file differs from `HEAD`.

What has to hold: **git says again what it said, whatever these programs say by then** (`answer_stays`). It's asked at four moments:
1. `q`: Lake's own question, as the build begins;
2. `a`: the stamps are taken, once the build is through, and none is younger than the build (`Kept.begun`, which is asked of every file of a run);
3. `d`: which files differ is asked, by `git diff-index`, which goes the way of `git diff` as far as the queue, starts no program and writes nothing;
4. `r`: the stamps are compared, before the output is printed again.

The third has to come after the second. Asked before, a file could change in between: its new stamp would be kept, and with it that nothing differs
(`Controls.asked_before`). And one file that differs is enough for the answer to change with no stamp (`Controls.one_that_differs`).

What's taken from git's source (2.30 and 2.53 read: `diff-lib.c` `run_diff_index`, `diff.c` `diffcore_std`, `diff_flush`, `diff_result_code`): both commands
queue the same pairs, which `HEAD`, the index and the files say (`queued`); `git diff` then drops, joins and orders some of them, and makes none of nothing
(`diffcore`, `made_of_some`); and programs are asked, and the exit code is 1, only for pairs that are left (`code`).

| here | in the code | as read |
|---|---|---|
| `Kept.taken`, then `Kept.none`; which files are stamped | `ports/slean-lake/src/plan/git.rs` `repository` | `aef1d9ce` |
| which settings name such a program | `ports/slean-lake/src/plan/git.rs` `configuration` | `e340be64` |
| `queued` as `git diff-index` prints it | `ports/slean-lake/src/plan/git.rs` `asked` | `7d1d4924` |
-/

namespace NothingToShow

variable {Seen Stamps Program Pair : Type}

/-- Git, as far as `git diff --exit-code HEAD` goes. -/
structure Git (Seen Program Pair : Type) where
  /-- The pairs of versions that differ, by `HEAD`, the index and the files. -/
  queued : Seen → List Pair
  /-- What's left of them. -/
  diffcore : Seen → List Pair → List Pair
  made_of_some : ∀ s q p, p ∈ diffcore s q → ∃ r, r ∈ q
  /-- Whether one is a difference, as the user's programs show it, if there are any for it. -/
  differs : Seen → Program → Pair → Bool

/-- The exit code. -/
def Git.code (g : Git Seen Program Pair) (s : Seen) (by' : Program) : Nat :=
  if (g.diffcore s (g.queued s)).any (g.differs s by') then 1 else 0

/-- The files at each moment, what the plan sees of them, and what the user's programs would say. -/
structure World (Seen Stamps Program : Type) where
  seen : Nat → Seen
  stamps : Nat → Stamps
  program : Nat → Program
  /-- A stamp that's the same at two moments was so all the time between, and nothing was written (`FileId`, spec 003 FR14). -/
  tells : ∀ i j k, i ≤ j → j ≤ k → stamps i = stamps k → seen j = seen i

/-- What's asked before a run is kept, with a setting that names such a program. -/
structure Kept (g : Git Seen Program Pair) (w : World Seen Stamps Program) (q a d : Nat) : Prop where
  begun : w.seen q = w.seen a
  taken : a ≤ d
  none : g.queued (w.seen d) = []

theorem code_of_nothing (g : Git Seen Program Pair) (s : Seen) (p : Program) (h : g.queued s = []) : g.code s p = 0 := by
  have empty : g.diffcore s (g.queued s) = [] := by
    cases e : g.diffcore s (g.queued s) with
    | nil => rfl
    | cons x xs =>
      have ⟨r, hr⟩ := g.made_of_some s (g.queued s) x (by simp [e])
      simp [h] at hr
  simp [Git.code, empty]

/-- **Where the stamps are as they were, git says what it said to Lake**, whatever the programs would say now. -/
theorem answer_stays (g : Git Seen Program Pair) (w : World Seen Stamps Program) (q a d r : Nat) (k : Kept g w q a d) (later : d ≤ r)
    (holds : w.stamps a = w.stamps r) : g.code (w.seen r) (w.program r) = g.code (w.seen q) (w.program q) := by
  have at_d : w.seen d = w.seen a := w.tells a d r k.taken later holds
  have at_r : w.seen r = w.seen a := w.tells a r r (Nat.le_trans k.taken later) (Nat.le_refl r) holds
  have none : g.queued (w.seen a) = [] := at_d ▸ k.none
  rw [at_r, k.begun, code_of_nothing g _ _ none, code_of_nothing g _ _ none]

namespace Controls

/-- One file, whose text is a number: what differs from `HEAD`'s, 0, is one pair, and the program says whether it's a difference. -/
def git : Git Nat Bool Unit where
  queued s := if s = 0 then [] else [()]
  diffcore _ q := q
  made_of_some _ _ p h := ⟨p, h⟩
  differs _ says _ := says

/-- The file is written at the moment 1, and a program of the user's changes its mind at 3. -/
def world : World Nat Nat Bool where
  seen t := if t = 0 then 0 else 1
  stamps t := if t = 0 then 0 else 1
  program t := decide (3 ≤ t)
  tells i j k ij jk same := by
    by_cases i0 : i = 0 <;> by_cases k0 : k = 0 <;> by_cases j0 : j = 0 <;> simp_all <;> omega

/-- Which files differ asked at 0, before the stamps are taken at 1: nothing differs, the stamps hold at 4, and the answer is another one than at 1. -/
theorem asked_before : git.queued (world.seen 0) = [] ∧ world.stamps 1 = world.stamps 4 ∧
    git.code (world.seen 4) (world.program 4) ≠ git.code (world.seen 1) (world.program 1) := by decide

/-- With a file that differs, the stamps hold from 1 to 4 and the answer doesn't. -/
theorem one_that_differs : git.queued (world.seen 1) ≠ [] ∧ world.stamps 1 = world.stamps 4 ∧
    git.code (world.seen 4) (world.program 4) ≠ git.code (world.seen 1) (world.program 1) := by decide

end Controls

#print axioms answer_stays
#print axioms Controls.asked_before
#print axioms Controls.one_that_differs

end NothingToShow

import TasksAsLeans.Line

/-!
# What's proved, and what isn't

`AsOfficial`: for any program, any number of workers from one on, and any fair run with slean's task manager (`Line.lean`) there's a fair run with official Lean's (`Official.lean`) that
goes through the same memories in the same order, from the start to the end of the process. All output and every exit code is memory. And the main thread ends in the one if and only
if it does in the other: so no program hangs with slean's alone (`AsOfficial.ends`). `Theorem.lean` proves it (`as_official`).

**It's proved of two models.** That they do what the two programs do is by reading them side by side: Lean can't check that. So who wants to know whether it's true reads `Official.lean`
beside Lean's C++, `Line.lean` beside slean's `task.rs`, and this file; all other files are the proof, which Lean checks. `Line.lean` has a table of the functions that it was read
against, and `cargo xtask proof-check` turns red when one of them changes. `Main.lean` runs both models on small programs, for whoever changes one of them.

**These things aren't in the models, so the theorem says nothing of them:**

* tasks of more than one program in a process: several modules at a time, Lake's own beside them, and those that a session leaves behind when it ends;
* the event loop (timers, sockets), whose thread leaves a `sync` task to another one in slean;
* a system that refuses a thread, and `LEAN_NUM_THREADS=0`, with which there's no task manager;
* tasks that slean's own code makes beside the program's: official Lean's manager would count each as one more at work, and a program that comes to its end there could stand still. There are none in a compiled program, also where it runs Lean's own elaborator:
  whoever checks a theorem ahead of its turn is no task (spec 014 FR107);
* the workers beyond `LEAN_NUM_THREADS` that slean allows while its own code waits in a task (spec 010 FR47): Lake's alone, and that of a task that loads a library while
  several runs share the process;
* the order in which processors see what others have written;
* which thread a task runs on. A program can see that: `IO.getTID` says it, and what a task sets with `IO.setStdout` stays with its worker for the next one;
* when something is freed: a dropped task's value may hold the last reference to a promise, which has its value by that;
* the message that `Task.get` prints in a `sync` task.

Official Lean's run may need a worker to wake up without being told to (`Official.comes`), which C++ allows of a condition variable, and which seldom happens.

A run is what happens from the start on, for ever; where nothing happens any more it stays where it is. It's fair if whoever could go on again and
again does so again and again: a thread, or a worker that waits at the queue. (With less than that no program that waits for a lock would have to end.)
-/

namespace Tasks

structure Run (S W : Type) (start : S) (moves : S → W → Option S) where
  at_ : Nat → S
  /-- Who moves, if anybody does. -/
  who : Nat → Option W
  begins : at_ 0 = start
  goes : ∀ n, match who n with
    | none => at_ (n + 1) = at_ n
    | some w => moves (at_ n) w = some (at_ (n + 1))

def Run.Fair {S W start moves} (r : Run S W start moves) : Prop :=
  ∀ w, (∀ n, ∃ m, n ≤ m ∧ (moves (r.at_ m) w).isSome) → ∀ n, ∃ m, n ≤ m ∧ r.who m = some w

variable {M L V : Type}

def Official.start (n : Nat) (mem : M) (main : L) : State M L V :=
  { mem, max := n, threads := fun i => if i = 0 then some { frames := [.runs none main] } else none }
def Line.start (n : Nat) (mem : M) (main : L) : LSt M L V :=
  { mem, max := n, threads := fun i => if i = 0 then some { frames := [.runs none main] } else none }

/-- `theirs` goes through the memories that `ours` goes through, in the same order, and through no other ones; and the main thread ends in the one if and only if it does in the other.
The step `k` of slean's is where official Lean's run has got to at `f k`. -/
structure Same {P : Prog M L V} {S : LSt M L V} {S' : State M L V} (ours : Run (LSt M L V) Line.Who S (Line.moves P))
    (theirs : Run (State M L V) Official.Who S' (Official.moves P)) (f : Nat → Nat) : Prop where
  begins : f 0 = 0
  order : ∀ k, f k ≤ f (k + 1)
  far : ∀ m, ∃ k, m ≤ f k
  mem : ∀ k, (theirs.at_ (f k)).mem = (ours.at_ k).mem
  /-- In between it's the memory before slean's step, and then the one after it. -/
  between : ∀ k, ∃ m, f k ≤ m ∧ m ≤ f (k + 1) ∧ (∀ n, f k ≤ n → n < m → (theirs.at_ n).mem = (ours.at_ k).mem) ∧ ∀ n, m ≤ n → n ≤ f (k + 1) → (theirs.at_ n).mem = (ours.at_ (k + 1)).mem
  main : ∀ k, ((theirs.at_ (f k)).threads 0).isNone ↔ ((ours.at_ k).threads 0).isNone

/-- **slean's manager does nothing that official Lean's couldn't.** For any program, any number of workers but 0 (then there's no manager at all) and any fair run with slean's manager there's
a fair run with official Lean's that goes through the same memories in the same order (all output and every exit code is memory), and in which the
main thread ends if and only if it does here.

The same runs, not the same likelihood: there are programs that hang with official Lean's manager only where a task is slow to begin, and slean's may be slow there more often. -/
def AsOfficial : Prop :=
  ∀ (M L V : Type) (P : Prog M L V) (n : Nat) (mem : M) (main : L) (ours : Run (LSt M L V) Line.Who (Line.start n mem main) (Line.moves P)), 0 < n → ours.Fair →
    ∃ (theirs : Run (State M L V) Official.Who (Official.start n mem main) (Official.moves P)) (f : Nat → Nat), theirs.Fair ∧ Same ours theirs f

/-- **No program hangs with slean's alone:** one whose main thread ends in every fair run with official Lean's manager ends in every fair run here. -/
theorem AsOfficial.ends (h : AsOfficial) (P : Prog M L V) (n : Nat) (mem : M) (main : L) (pos : 0 < n)
    (always : ∀ theirs : Run (State M L V) Official.Who (Official.start n mem main) (Official.moves P), theirs.Fair →
      ∃ N, ∀ m, N ≤ m → ((theirs.at_ m).threads 0).isNone)
    (ours : Run (LSt M L V) Line.Who (Line.start n mem main) (Line.moves P)) (fair : ours.Fair) : ∃ k, ((ours.at_ k).threads 0).isNone := by
  obtain ⟨theirs, f, fair', same⟩ := h M L V P n mem main ours pos fair
  obtain ⟨N, hN⟩ := always theirs fair'
  obtain ⟨k, hk⟩ := same.far N
  exact ⟨k, (same.main k).mp (hN _ hk)⟩

/-- **And no other memory:** whatever is so of every memory that official Lean's fair runs go through is so here. -/
theorem AsOfficial.always (h : AsOfficial) (P : Prog M L V) (n : Nat) (mem : M) (main : L) (pos : 0 < n) (p : M → Prop)
    (always : ∀ theirs : Run (State M L V) Official.Who (Official.start n mem main) (Official.moves P), theirs.Fair → ∀ m, p (theirs.at_ m).mem)
    (ours : Run (LSt M L V) Line.Who (Line.start n mem main) (Line.moves P)) (fair : ours.Fair) (k : Nat) : p (ours.at_ k).mem := by
  obtain ⟨theirs, f, fair', same⟩ := h M L V P n mem main ours pos fair
  rw [← same.mem k]; exact always theirs fair' _

end Tasks

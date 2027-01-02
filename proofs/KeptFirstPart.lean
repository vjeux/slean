/-!
# A command that goes on from an earlier run of itself (spec 043 FR43)

Somebody edits the end of a proof. Lean's own elaborator keeps the theorem's statement and the proof's first tactics from the version before, with the state behind each, and only does the rest again.
What was asked for to make the kept part isn't asked again.

Below an edit slean gives a command back if everything that it had asked for is as it was, by what's noted of it. So the notes of such a run have to have what the earlier run asked for, and what those
before that one asked for. Until Jan 2, 2027 they had the new run's questions alone, and a theorem was given back although something had changed that its first part went by.

**What has to hold:** if each noted question has the answer now that it had then, a run from nothing makes what's given back, however many versions came one behind the other and wherever each of them went on.
`given_back_rightly` says so.

**Taken as given:** a step does the same whenever it gets the same state and the same answers, and everything that it asks for is noted (spec 043 FR19 to FR40 are about that). Each run begins with the same
state: Lean hands a command's snapshot on only as long as nothing above the command was edited.

Nobody is told how much of the earlier run is kept, so the code takes over all that's noted of it, which is more than `n` steps' notes. That's what `goes_on` has, too.

| here | in the code | as read |
|---|---|---|
| `Comes.goes_on`: the earlier notes and the new ones | `engines/slean-record/src/lib.rs` `Recording::behind` | `0120300e` |
| that there's an earlier run | `engines/slean-record/src/lib.rs` `goes_on` | `b7a6a8de` |
| its notes are all there | `engines/slean-record/src/lib.rs` `Past::known` | `39c09711` |
-/

namespace KeptFirstPart

variable {Q A S : Type}

/-- What a step does with the state that it gets: it asks, goes on by each answer, and leaves a state. -/
inductive Asks (Q A S : Type) where
  | leaves (s : S)
  | asks (q : Q) (next : A → Asks Q A S)

/-- The state that it leaves, where `e` answers. -/
def Asks.run (e : Q → A) : Asks Q A S → S
  | leaves s => s
  | asks q next => (next (e q)).run e

/-- What's noted of it: each question with its answer. -/
def Asks.noted (e : Q → A) : Asks Q A S → List (Q × A)
  | leaves _ => []
  | asks q next => (q, e q) :: (next (e q)).noted e

abbrev Step (Q A S : Type) := S → Asks Q A S

/-- The states behind each of these steps, the first of which gets `s`. Lean keeps one behind a theorem's statement and one behind each tactic. -/
def states (e : Q → A) : S → List (Step Q A S) → List S
  | _, [] => []
  | s, t :: ts => (t s).run e :: states e ((t s).run e) ts

/-- What's noted of these steps. -/
def notes (e : Q → A) : S → List (Step Q A S) → List (Q × A)
  | _, [] => []
  | s, t :: ts => (t s).noted e ++ notes e ((t s).run e) ts

/-- What a version of the command is made of, what it left, and what's noted of it. -/
structure Version (Q A S : Type) where
  steps : List (Step Q A S)
  left : List S
  noted : List (Q × A)

/-- The state behind the last of these, or the first one. -/
def behind (start : S) (left : List S) : S := left.getLast?.getD start

/-- How a version comes about: all of it runs; or the first `n` steps are as they were in the version before, and the states behind them are kept. (What answers can be another one each time: a reference cell
that somebody has written in between.) -/
inductive Comes (start : S) : Version Q A S → Prop
  | new (e : Q → A) (steps : List (Step Q A S)) : Comes start ⟨steps, states e start steps, notes e start steps⟩
  | goes_on (e : Q → A) {v : Version Q A S} (before : Comes start v) (n : Nat) (rest : List (Step Q A S)) :
      Comes start ⟨v.steps.take n ++ rest, v.left.take n ++ states e (behind start (v.left.take n)) rest, v.noted ++ notes e (behind start (v.left.take n)) rest⟩

/-- A step does the same where its questions have the same answers. -/
theorem run_same {e e' : Q → A} : ∀ {t : Asks Q A S}, (∀ x ∈ t.noted e, e' x.1 = x.2) → t.run e' = t.run e
  | .leaves _, _ => rfl
  | .asks q next, same => by
    have here : e' q = e q := same (q, e q) (.head _)
    show (next (e' q)).run e' = (next (e q)).run e
    rw [here]
    exact run_same fun x hx => same x (.tail _ hx)

theorem states_same {e e' : Q → A} : ∀ {steps : List (Step Q A S)} {s : S}, (∀ x ∈ notes e s steps, e' x.1 = x.2) → states e' s steps = states e s steps
  | [], _, _ => rfl
  | t :: ts, s, same => by
    have here : (t s).run e' = (t s).run e := run_same fun x hx => same x (List.mem_append_left _ hx)
    simp only [states, here]
    rw [states_same fun x hx => same x (List.mem_append_right _ hx)]

theorem states_append {e : Q → A} : ∀ {first : List (Step Q A S)} {rest : List (Step Q A S)} {s : S},
    states e s (first ++ rest) = states e s first ++ states e (behind s (states e s first)) rest
  | [], _, _ => rfl
  | t :: ts, rest, s => by
    have last : behind s (states e s (t :: ts)) = behind ((t s).run e) (states e ((t s).run e) ts) := by
      simp only [states, behind, List.getLast?_cons, Option.getD_some]
    rw [last]
    simp only [List.cons_append, states]
    rw [states_append]

theorem states_take {e : Q → A} : ∀ {steps : List (Step Q A S)} {s : S} {n : Nat}, states e s (steps.take n) = (states e s steps).take n
  | [], _, _ => by simp [states]
  | _ :: _, _, 0 => by simp [states]
  | t :: ts, s, n + 1 => by simp [states, states_take]

/-- **What's given back is what a run from nothing makes,** if each question that's noted has the answer now that it had then. -/
theorem given_back_rightly {start : S} {v : Version Q A S} (comes : Comes start v) {now : Q → A} (same : ∀ x ∈ v.noted, now x.1 = x.2) :
    states now start v.steps = v.left := by
  induction comes with
  | new e steps => exact states_same same
  | @goes_on e v _ n rest ih =>
    have kept : states now start (v.steps.take n) = v.left.take n := by
      rw [states_take, ih fun x hx => same x (List.mem_append_left _ hx)]
    show states now start (v.steps.take n ++ rest) = _
    rw [states_append, kept, states_same fun x hx => same x (List.mem_append_right _ hx)]

/-! ## Controls -/

/-- The first step goes by how a lemma above is proved, and the second by nothing. -/
def says : Step Unit Nat Nat := fun _ => .asks () .leaves
def ends (k : Nat) : Step Unit Nat Nat := fun s => .leaves (s + k)

/-- **Without the earlier run's notes it's wrong:** the second step is edited, the lemma has another proof then (2 for 1), and nothing that's noted of the new run is otherwise. -/
example :
    let then_ : Unit → Nat := fun _ => 1
    let now : Unit → Nat := fun _ => 2
    let first := states then_ 0 [says, ends 10]
    let kept := first.take 1
    let left := kept ++ states then_ (behind 0 kept) [ends 20]
    notes then_ (behind 0 kept) [ends 20] = [] ∧ states now 0 [says, ends 20] ≠ left := by
  decide

/-- And with them it says so. -/
example : ∃ x ∈ notes (fun _ => 1) 0 [says, ends 10], (fun _ : Unit => 2) x.1 ≠ x.2 := by
  decide

#print axioms given_back_rightly

end KeptFirstPart

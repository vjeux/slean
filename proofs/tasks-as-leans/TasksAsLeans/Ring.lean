import TasksAsLeans.Line

/-!
# slean's queue for tasks (`engines/slean-rt-core/src/task_queue.rs`, spec 010 FR100, FR110, FR114)

What a thread's step hands in (`Line.lean`, `Entry`) is queued and counted in that step, and what can begin by it does. How many that are is said by the numbers alone that a queue keeps (`Counts`; `List` in the code),
without a look at any task: `Counts.claims`. `Ring.step` is a thread's step with that, and `Statement.lean` is about its runs.

**One operation of the queue's is one step here.** In the code that's one addition to a word where the word is closed (`Queue::adds`; that this does what `Queue::claims` does then is `Counts.Closed.adds`, in `Claims.lean`), or one
change of the other word where that one is (`Queue::begins_at_once`; `Counts.Free.atOnce` there, and `AtOnce.lean` for the task that it claims as it is), and else all that's done from `opens` to `closes`, with the queue's lock. That
these changes do it to the words' bits is `Word.lean`. What an operation does beside that is seen by nobody before it's done: a task says where
it is, the value is stored, places are drawn, tasks put into their slots (`Line.lean`, "How the code's steps are steps here"). That's by reading, not proved: Lean can't see it. `Search/Ring.lean` goes through small programs
access by access, in every order (`lake build ring`). It has found what no reading did: an end that had taken one off the number before it knew that there's one, and put it back with the lock, let a program hang.

**Where it's written down in another way:**
* A task stands in the row of its priority (`LSt.queue`). Its number in the ring, the slot where it lies and the map for those that find theirs full aren't here.
* One that has died stays in its row until those before it have begun, and counts for nothing. In the code its place is noted (`gone`), or, if it's an urgent one, it's out of its list at once.
* One that's queued by itself while the other word is closed has no place there: it says that it's claimed (`Claim::Urgent`, though it's an ordinary one), and nobody looks for it in the queue. Here it stands in its row, and
  begins from there in the same step.
* `made` says how many workers official Lean would have by now. The code has only those that have nothing to do (`idle`).
* As the process ends the code adds 2^40 to `places`; here `isOver` says that they don't matter any more.
* How many more run than may, as somebody comes back from a wait, is `places` below 0, in both.

**Not here:** which of the words is closed, if any is, which changes nothing (`Right.closed`, `Right.free`, `Counts.Closed.same`, `Counts.at_at`); more than one session's queue, and a session that ends (`Queue::leaves`); and the number of places changed before any task is
queued (`Queue::may_have`).

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `Ring.start` | `engines/slean-rt-core/src/task_queue.rs` `Queue::new` | `c30e9e8d` |
| `Counts.claims`: `makes`, `takes` | `engines/slean-rt-core/src/task_queue.rs` `Queue::claims` | `5a5ea388` |
| `Counts.above` | `engines/slean-rt-core/src/task_queue.rs` `List::many` | `ae52d5fa` |
| `hands` | `engines/slean-rt-core/src/task_queue.rs` `Queue::hands` | `fc4fae25` |
| `Counts.Closed.adds`: `hands`, where the word is closed | `engines/slean-rt-core/src/task_queue.rs` `Queue::adds` | `a5c33e6e` |
| `Counts.Free.atOnce`, `hands_itself`, `hands_none`: `hands`, where the other word is closed | `engines/slean-rt-core/src/task_queue.rs` `Queue::begins_at_once` | `c2aa7f55` |
| `Counts.at_`: what the lock guards, by the word's number; or by the two of the other word, `places` and `idle` | `engines/slean-rt-core/src/task_queue.rs` `Queue::opens` | `60919abf` |
| `Counts.Closed`, `Counts.Free`: when the one is closed, and when the other one | `engines/slean-rt-core/src/task_queue.rs` `Queue::closes` | `8e1d32ca` |
| `Counts.runs`: how many run, for whoever hasn't the lock | `engines/slean-rt-core/src/task_queue.rs` `Queue::running` | `cbdaf6db` |
| `Counts.tasks`: how many are queued or run, for the same | `engines/slean-rt-core/src/task_queue.rs` `Queue::tasks` | `a95ed98e` |
| the same, with the lock where no word says it: what else it adds up is in `proofs/NobodyGoesOn.lean` | `engines/slean-rt-core/src/task_queue.rs` `Queue::busy` | `09cc438a` |
| the same, for both of them | `engines/slean-rt-core/src/task_queue.rs` `Queue::counted` | `30fa9eb0` |
| `hands` for one session's tasks: the only one here | `engines/slean-rt-core/src/task.rs` `hand_parts` | `7f6306ce` |
| `LSt.draws`: those that are claimed for others | `engines/slean-rt-core/src/task_queue.rs` `Queue::begin` | `78dfb8df` |
| `LSt.draws`: an urgent one | `engines/slean-rt-core/src/task_queue.rs` `List::first` | `780c3474` |
| `LSt.draws`: an ordinary one, without the dead ones before it | `engines/slean-rt-core/src/task_queue.rs` `Queue::draws` | `60bd4ff6` |
| the same: whether it's dead | `engines/slean-rt-core/src/task_queue.rs` `Queue::is_gone` | `e34dab7f` |
| `kills` | `engines/slean-rt-core/src/task_queue.rs` `Queue::kills` | `473687b8` |
| `Entry.waits`, in `hands` | `engines/slean-rt-core/src/task_queue.rs` `Queue::begins_to_wait` | `0c9f7cd7` |
| `gives` | `engines/slean-rt-core/src/task_queue.rs` `Queue::wait_is_over` | `18df3720` |
| `ends` | `engines/slean-rt-core/src/task_queue.rs` `Queue::ends` | `1ffe3933` |
| `ends` | `engines/slean-rt-core/src/task_queue.rs` `Queue::is_over` | `fe0f005b` |
| `Act.phase`: whether a queued one has begun | `engines/slean-rt-core/src/task_queue.rs` `Queue::has_begun` | `6fedf096` |
| whoever has claimed a place gets the task that was put there | `engines/slean-rt-core/src/task_queue.rs` `Queue::takes` | `e741e28b` |
| the same | `engines/slean-rt-core/src/task_queue.rs` `Queue::put` | `d772a80f` |
| the same | `engines/slean-rt-core/src/task_queue.rs` `Queue::read` | `f2f8ed4d` |
-/

namespace Tasks
open LSt

/-- What decides who begins: the numbers that a queue's lock guards (`List`). While the word is closed one number there says `queued`, `places` and `idle` (`Word`, `Counts.at_`). -/
structure Counts where
  /-- The ordinary tasks that are queued, live and are nobody's yet. -/
  queued : Int := 0
  /-- And the urgent ones (`List::many`). -/
  above : Int := 0
  /-- The workers that official Lean would have made and that have nothing to do. -/
  idle : Int := 0
  /-- How many more tasks may run. (Less than none after somebody has come back from a wait.) -/
  places : Int
  /-- No worker is made any more, and none is held back. (The code adds 2^40 to `places` then: so many tasks never run at once.) -/
  isOver : Bool := false

/-- What a thread does with the counts. -/
inductive How where
  | queues
  /-- Its task, a worker's, has ended, and it takes the next one. -/
  | ends
  /-- Its task waits for another one. -/
  | waits
deriving DecidableEq

/-- What was claimed. -/
structure Claims where
  /-- What the counts are after it. -/
  c : Counts
  /-- For others: so many urgent ones, and so many ordinary ones. -/
  first : Int := 0
  more : Int := 0
  /-- For the thread itself, whose task has ended: an urgent one (`true`), an ordinary one, or none. -/
  own : Option Bool := none

/-- How many that are. -/
def Claims.all (q : Claims) : Nat := (q.first + q.more).toNat + q.own.isSome.toNat

/-- Whether official Lean has an idle worker that could take one more, and finds none that lives: then it lets go of the dead ones. -/
def Claims.looks (q : Claims) (how : How) : Bool := (0 < q.c.idle || how = .ends && q.own.isNone) && (q.c.isOver || 0 < q.c.places)

/-- `Queue::claims`, its first half: a thread that begins to wait gives up its place, and official Lean's `wait_for` makes a worker for it where none is idle, without a limit. Where none is idle as `new` are queued
(dead ones with them), a worker is made for each as long as one more may be. -/
def Counts.makes (c : Counts) (new : Int) (how : How) : Counts :=
  let c := if how = .waits then { c with places := c.places + 1, idle := if c.idle = 0 ∧ c.isOver = false then 1 else c.idle } else c
  { c with idle := if c.idle = 0 ∧ c.isOver = false then max (min new c.places) 0 else c.idle }

/-- `Queue::claims`, its second half: for each idle one that may run one is claimed, urgent ones first. Then a thread whose task has ended takes the next one if there's one that may run, and is idle else; as the
process ends it leaves. -/
def Counts.takes (c : Counts) (how : How) : Claims :=
  let left := c.queued + c.above
  let begins := if c.isOver then min left c.idle else min (min left c.idle) (max c.places 0)
  let first := min begins c.above
  let c : Counts := { queued := c.queued - (begins - first), above := c.above - first, idle := c.idle - begins, places := c.places - begins, isOver := c.isOver }
  if how = .ends then
    if (c.isOver ∨ 0 < c.places + 1) ∧ 0 < c.above + c.queued then
      if 0 < c.above then { c := { c with above := c.above - 1 }, first, more := begins - first, own := some true } else
      { c := { c with queued := c.queued - 1 }, first, more := begins - first, own := some false }
    else { c := { c with idle := if c.isOver then c.idle else c.idle + 1, places := c.places + 1 }, first, more := begins - first }
  else { c, first, more := begins - first }

/-- **`Queue::claims`:** `new` were queued in this step, dead ones with them, and the thread does `how`. -/
def Counts.claims (c : Counts) (new : Int) (how : How) : Claims := (c.makes new how).takes how

/-- `s` has the tasks, the threads and the memory: its line is empty, and `made` is how many workers official Lean would have by now, which the code doesn't say any more: those that are idle and those that
have a task. -/
structure RSt (M L V : Type) where
  s : LSt M L V
  c : Counts

variable {M L V : Type}

/-- **The first `n` living ones that are queued begin** (`Queue::begin`, `Queue::draws`, `List::first`): the urgent ones first, and those that came first. Each gives up its closure, and a worker comes for it
later. Dead ones on the way are let go of, and with `more` those behind them, too: they count for nothing, so nobody can tell. -/
def LSt.draws (more : Bool) : (fuel n : Nat) → LSt M L V → LSt M L V
  | 0, _, s => s
  | f + 1, n, s => if n = 0 && !more then s else match s.first with
    | none => s
    | some (t, s') => if (s'.tasks t).any (·.dead) then s'.draws more f n else
      if n = 0 then s else match s'.begins t with
      | some (s', l) => (s'.add t l true false).draws more f (n - 1)
      | none => s'

namespace Ring

/-- Whether `t` is one for the queue, and `p` is so of its priority and of whether it's dead. -/
def isOne (s : LSt M L V) (p : Nat → Bool → Bool) (t : Tid) : Bool := (s.tasks t).any fun x => match x.kind with | .queued q => p q x.dead | _ => false
/-- How many of these are. -/
def among (s : LSt M L V) (ts : List Tid) (p : Nat → Bool → Bool) : Nat := ts.countP (isOne s p)

/-- **`Queue::hands`: what a step of a thread's hands in** is queued and counted, workers are made for it, and what can begin by it does. -/
def hands (s : LSt M L V) (c : Counts) (e : Entry) : RSt M L V :=
  let ordinary := among s e.free fun p dead => p = 0 && !dead
  let urgent := among s e.free fun p dead => p ≠ 0 && p ≤ 8 && !dead
  let new := among s e.free fun _ dead => !dead || e.late
  let how : How := if e.settle then .ends else if e.waits then .waits else .queues
  let q := ({ c with queued := c.queued + ordinary, above := c.above + urgent } : Counts).claims new how
  let s := e.free.foldl (fun s t => s.hand false t e.late) { s with line := [] }
  let s := s.draws (q.looks how) s.queued q.all
  { s := { s with made := q.c.idle.toNat + s.withTask }, c := q.c }

/-- What's in the line after a thread's step (`Line.step`) is handed in with it. -/
def after (c : Counts) (s : LSt M L V) : RSt M L V := match s.line with
  | [] => { s, c }
  | e :: _ => hands s c e

/-- `Queue::kills`: `t`, which nobody has any more, is counted no more if it's queued. -/
def kills (s : LSt M L V) (c : Counts) (t : Tid) : Counts := match s.tasks t with
  | none => c
  | some x => match x.kind with
    | .queued p => if x.dead || !(s.queue p).contains t then c else if p = 0 then { c with queued := c.queued - 1 } else if p ≤ 8 then { c with above := c.above - 1 } else c
    | _ => c

/-- `Queue::ends`: the process ends. What idle workers take begins, and then there's no idle one any more. -/
def ends (s : LSt M L V) (c : Counts) : RSt M L V :=
  let q := ({ c with isOver := true } : Counts).claims 0 .queues
  let s := s.draws (q.looks .queues) s.queued q.all
  { s := { s with made := s.withTask }, c := { q.c with idle := 0 } }

/-- What the thread `i` does next, if that's a step of its code: whose code that is, and what stands below. -/
def next (P : Prog M L V) (s : LSt M L V) (i : Thr) : Option (Option Tid × Act M L V × List (LFr L)) := (s.threads i).bind fun h =>
  if h.ready && h.waits.isNone then match h.frames with
    | .runs c l :: fs => some (c, P.act l, fs)
    | _ => none
  else none

/-- **A step of the thread `i`.** -/
def step (P : Prog M L V) (r : RSt M L V) (i : Thr) : Option (RSt M L V) := match next P r.s i with
  | some (c, .shut k, fs) => some (ends (({ r.s with shut := true } : LSt M L V).goes i (.runs c k :: fs)) r.c)
  | some (_, .drop t _, _) => (Line.step P r.s i).map (after (kills r.s r.c t))
  | _ => (Line.step P r.s i).map (after r.c)

/-- `Queue::wait_is_over`: the thread `i`, which has waited and is told, takes its place back. -/
def gives (r : RSt M L V) (i : Thr) : Option (RSt M L V) := do
  let h ← r.s.threads i
  if h.told && h.lends then return { s := r.s.setThread i { h with lends := false }, c := { r.c with places := r.c.places - 1 } } else none

inductive Who where
  | thread (i : Thr)
  /-- A worker whose `bind` waits ends there, as with a task's end. -/
  | back
  | gives (i : Thr)

def moves (P : Prog M L V) (r : RSt M L V) : Who → Option (RSt M L V)
  | .thread i => step P r i
  | .back => (Line.returns r.s).map (after r.c)
  | .gives i => gives r i

end Ring
end Tasks

import TasksAsLeans.Line

/-!
# Which state of official Lean's a state of slean's stands for

`abs s` is `s` with the line worked off. Those who gave up their place and whose task has its value by then still wait in it, until their return stands in the line (`Line.ends`). From
then on they have gone on in it.
-/

namespace Tasks

def LFr.abs {L : Type} : LFr L → Option (Frame L)
  | .runs t l => some (.runs t l)
  | .hands r => some (.hands r)
  | .looked t t1 l => some (.looked t t1 l)
  | .adds t t1 => some (.adds t t1)
  | .starts t => some (.starts t)

section
variable {M L V : Type}

/-- The thread of official Lean's that `h` stands for, in the state `s` with the line worked off. -/
def LSt.thread (P : Prog M L V) (s : LSt M L V) (h : LTh L) : Option (Thread L) :=
    let fs := h.frames.filterMap LFr.abs
    if fs.isEmpty then none else
    match h.waits, fs with
    | some ts, .runs c l :: below =>
      if h.lends || h.asked then some { frames := fs, worker := h.worker, waits := some ts, lends := h.lends, told := h.told } else
      -- it gave up its place and has it back: it has gone on. (Whoever gave up none hasn't asked yet: that nobody can see.)
      match s.pool c, P.act l with
      | true, .wait t k => match (s.tasks t).bind (·.val) with
        | some v => some { frames := .runs c (k v) :: below, worker := h.worker }
        | none => some { frames := fs, worker := h.worker }
      | _, _ => some { frames := fs, worker := h.worker }
    | _, _ => some { frames := fs, worker := h.worker }

/-- The state of official Lean's with what's in the line left out; `k` workers are made and haven't had the lock. -/
def LSt.raw (P : Prog M L V) (s : LSt M L V) (k : Nat := 0) (lock : Option Holder := none) : State M L V :=
  { mem := s.mem, tasks := s.tasks, nextTask := s.nextTask, threads := fun i => (s.threads i).bind (s.thread P), queue := s.queue, max := s.max, shut := s.shut
    lock, made := s.made, starting := k, back := s.back }

def LSt.abs (P : Prog M L V) (s : LSt M L V) : State M L V :=
  let s := s.locked
  { mem := s.mem, tasks := s.tasks, nextTask := s.nextTask, threads := fun i => (s.threads i).bind (s.thread P), queue := s.queue, max := s.max, shut := s.shut
    made := s.made, starting := 0, back := s.back }

end

end Tasks

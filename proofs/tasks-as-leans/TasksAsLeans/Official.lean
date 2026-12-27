/-!
# Official Lean's task manager, step by step (`task_manager` in `src/runtime/object.cpp`, Lean 4.36.0)

A program is anything that threads do with a shared memory, tasks and promises (`Prog`). `Official.step` is what a thread of official Lean's does next,
with the manager's one lock (`State.lock`) held or taken where the C++ code does so. What it does between two points that others can see is one step.

Workers are counted as the C++ code counts them (`made`, `starting`, `idle`): a new one is made only if none is idle at the moment of queueing, one that
waits at the queue is idle until it has the lock and a task, and one that was just made isn't until it has the lock, when it looks at the queue at once. A worker that waits may
come at any time (`comes`): C++ lets a condition variable wake without a `notify`. When the process ends (`shut`) none is made any more, and each one that finds the queue empty leaves
for good (`leaves`): what's queued after the last one has left never runs.

Each run of this model is one of the C++ code's. That one can do a little more:
* the rest of a `bind` stands in its task a moment before its thread has the lock again, so somebody may be told a moment earlier that the task waits;
* a task that was dropped before it could run gets its thread all the same, if it's one with a thread of its own, and that does nothing. Here it's dropped at once;
* a worker whose task was dropped while it ran gives the lock back for a moment to let go of the value (`run_task`).

The steps are read off the C++ source: `src/runtime/object.cpp` from `class task_manager` to its natural numbers, with the digest `15f1b16c` (spec 010 FR114). It's the same text in 4.33.1,
4.34.1, 4.35.0, 4.36.0, 4.37.0 and 4.37.1.
-/

namespace Tasks

abbrev Tid := Nat
abbrev Thr := Nat

/-- Where a task runs: in the queue of its priority (0 to 8); on a thread of its own; or on the thread that ends what it waits for (`sync := true`). -/
inductive Kind where
  | queued (prio : Nat)
  | dedicated
  | sync
deriving DecidableEq, Repr, Hashable

/-- It goes into the manager's queue. -/
def Kind.isQueued : Kind → Bool
  | .queued _ => true
  | _ => false

/-- `IO.TaskState`. -/
inductive Phase where
  | waiting | running | finished
deriving DecidableEq, Repr

/-- What a thread's code does next. `L` is all that the code knows, `M` the memory that all share, `V` a value. -/
inductive Act (M L V : Type) where
  /-- A step with the memory: a reference that's read, written or exchanged, the clock, a mutex. `none`: not now. -/
  | mem (f : M → Option (M × L))
  /-- `Task.spawn`, `IO.asTask`. -/
  | spawn (kind : Kind) (code : L) (k : Tid → L)
  /-- `Task.map`, `Task.bind`, `IO.mapTask`, `IO.bindTask`: a task that waits for `t`. (Where a `sync` one finds its `t` ended there's no new task:
  the code goes on by itself after `peek`.) -/
  | dep (t : Tid) (kind : Kind) (code : V → L) (k : Tid → L)
  /-- `IO.Promise.new`. -/
  | promise (k : Tid → L)
  /-- `IO.Promise.resolve`, and with `none` for a value the end of a promise that nobody holds any more. -/
  | resolve (t : Tid) (v : V) (k : L)
  /-- The value of `t`, if it's there, looked at without the lock. -/
  | peek (t : Tid) (k : Option V → L)
  /-- `Task.get`, `IO.wait`. -/
  | wait (t : Tid) (k : V → L)
  /-- `IO.waitAny`. -/
  | waitAny (ts : List Tid) (k : Tid → L)
  /-- `IO.getTaskState`, `IO.hasFinished`. -/
  | phase (t : Tid) (k : Phase → L)
  /-- `IO.cancel`; `IO.checkCanceled`. -/
  | cancel (t : Tid) (k : L)
  | canceled (k : Bool → L)
  /-- The last reference to `t` goes. -/
  | drop (t : Tid) (k : L)
  /-- The code ends with a value; or, a `bind`'s, with a task whose value it takes. -/
  | ret (v : V)
  | retTask (t : Tid)
  /-- The process ends (`~task_manager`): no worker is made any more, none is held back, and one that finds nothing queued leaves for good; -/
  | shut (k : L)
  /-- and it waits until all workers have left, and no task has a thread of its own any more. What's queued by then never runs. -/
  | join (k : L)

structure Prog (M L V : Type) where
  act : L → Act M L V
  /-- The code of a `bind` once its inner task has ended with `v`: it returns that. -/
  give : V → L

structure Task (L V : Type) where
  kind : Kind
  /-- `m_value`. -/
  val : Option V := none
  /-- `m_closure`: what it runs, and whose value it takes for that. Nothing once it has begun, and nothing for a promise. -/
  code : Option (Option Tid × (Option V → L)) := none
  /-- `m_head_dep`: those that wait for it, the last one first. -/
  deps : List Tid := []
  canceled : Bool := false
  /-- `m_deleted`. -/
  dead : Bool := false
  /-- It's a promise's. -/
  promise : Bool := false

/-- What a thread is in the middle of. -/
inductive Frame (L : Type) where
  /-- The code of the task `t`, or of none (the main thread). -/
  | runs (t : Option Tid) (l : L)
  /-- It hands on what a task that it ended set free, and has these left (the loop of `resolve_core`). -/
  | hands (rest : List Tid)
  /-- The code of `t`, a `bind`'s, gave the task `t1`, which had no value yet; -/
  | looked (t t1 : Tid) (l : L)
  /-- and `t` has the rest of its code, and is about to wait for `t1`. -/
  | adds (t t1 : Tid)
  /-- The thread that `t` has for itself, which hasn't had the lock yet: `t` hasn't begun. -/
  | starts (t : Tid)

structure Thread (L : Type) where
  /-- The innermost first. -/
  frames : List (Frame L)
  /-- A standard worker, with a task of the queue. -/
  worker : Bool := false
  /-- It waits for one of these. -/
  waits : Option (List Tid) := none
  /-- The manager has one worker more for that time (`m_max_std_workers`). -/
  lends : Bool := false
  /-- A task has ended since it waits (`m_task_finished_cv`). -/
  told : Bool := false

/-- Who has the manager's lock: a thread, or a worker that has no task and looks at the queue (the loop of `spawn_worker`'s thread). -/
inductive Holder where
  | thread (i : Thr)
  | looker
deriving DecidableEq

/-- The main thread is 0, and the one that has the task `t` to run is `t + 1`: which thread of the system that is nobody can see. -/
structure State (M L V : Type) where
  mem : M
  tasks : Tid → Option (Task L V) := fun _ => none
  nextTask : Tid := 0
  threads : Thr → Option (Thread L) := fun _ => none
  /-- `m_queues`. -/
  queue : Nat → List Tid := fun _ => []
  /-- `LEAN_NUM_THREADS`. -/
  max : Nat
  shut : Bool := false
  /-- Who holds the manager's lock. -/
  lock : Option Holder := none
  /-- `m_std_workers.size()`, less those that have left (`looks`); and how many of them haven't had the lock yet. -/
  made : Nat := 0
  starting : Nat := 0
  /-- Workers whose `bind` waits for its inner task now: they have given the lock back and come for it again. -/
  back : Nat := 0

variable {M L V : Type}

def upd {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

namespace State
variable (s : State M L V)

def setTask (t : Tid) (x : Task L V) : State M L V := { s with tasks := upd s.tasks t (some x) }
def setThread (i : Thr) (h : Thread L) : State M L V := { s with threads := upd s.threads i (some h) }
/-- The thread `i` goes on with these. With none left it's over. -/
def goes (i : Thr) (fs : List (Frame L)) : State M L V :=
  { s with threads := upd s.threads i (if fs.isEmpty then none else some { frames := fs, worker := (s.threads i).any (·.worker) }) }
/-- The thread for the task `t`. -/
def add (t : Tid) (l : L) (worker : Bool) : State M L V := { s with threads := upd s.threads (t + 1) (some { frames := [.runs (some t) l], worker }) }
/-- The task `t` has a thread for itself (`spawn_dedicated_worker`). -/
def ownThread (t : Tid) : State M L V := { s with threads := upd s.threads (t + 1) (some { frames := [.starts t] }) }

def holds (i : Thr) : State M L V := { s with lock := some (.thread i) }
def frees : State M L V := { s with lock := none }

/-- The thread `i` has the lock, or gets it. -/
def mine (i : Thr) : Bool := s.lock.isNone || s.lock == some (.thread i)

/-- The kind of the task that the thread runs. -/
def kindOf (t : Option Tid) : Option Kind := t.bind fun t => (s.tasks t).map (·.kind)

/-- The threads that there are and of which `p` is so. -/
def count (p : Thread L → Bool) : Nat := ((List.range (s.nextTask + 1)).filter fun i => (s.threads i).any p).length

/-- How many workers have a task, but for those whose task waits for another one. -/
def busy : Nat := s.count (fun h => h.worker && !h.lends) + s.back

/-- `m_idle_std_workers`. -/
def idle : Nat := s.made - s.starting - (s.count (·.worker) + s.back)

/-- What `wait_for` adds to `m_max_std_workers`. -/
def lent : Nat := s.count (·.lends)

/-- `spawn_worker`. -/
def spawns : State M L V := if s.shut then s else { s with made := s.made + 1, starting := s.starting + 1 }

/-- Whether one more worker may take a task: `m_std_workers.size() - m_idle_std_workers < m_max_std_workers`. (So one that was just made counts as busy until it
has had the lock. And what `wait_for` adds to `m_max_std_workers` is left out on both sides.) -/
def room : Bool := s.shut || s.starting + s.busy < s.max

/-- The first task of the highest priority, and the queue without it (`dequeue`). -/
def first : Option (Tid × State M L V) :=
  [8, 7, 6, 5, 4, 3, 2, 1, 0].findSome? fun p => match s.queue p with
    | [] => none
    | t :: ts => some (t, { s with queue := upd s.queue p ts })

def push (p : Nat) (t : Tid) : State M L V := { s with queue := upd s.queue p (s.queue p ++ [t]) }

/-- One that has found nothing queued: it's gone for good if the process ends. -/
def leaves : State M L V := if s.shut then { s with made := s.made - 1 } else s

/-- All have left. -/
def allLeft : Bool := s.starting = 0 && s.made = 0

/-- The code of `t` begins: what it is. -/
def begins (t : Tid) : Option (State M L V × L) := do
  let x ← s.tasks t
  let (from_, c) ← x.code
  return (s.setTask t { x with code := none }, c (from_.bind fun f => (s.tasks f).bind (·.val)))

/-- `notify_all`: a task has ended, and whoever waits looks again. -/
def tells : State M L V := { s with threads := fun i => (s.threads i).map fun h => { h with told := h.waits.isSome } }

/-- `t` has the value `v` now; `hands` are those that waited for it. They are canceled with it. -/
def stores (t : Tid) (v : V) : State M L V × List Tid := match s.tasks t with
  | none => (s, [])
  | some x =>
    let s := s.setTask t { x with val := some v, deps := [], code := none }
    (if x.canceled then { s with tasks := fun d => (s.tasks d).map fun y => if x.deps.contains d then { y with canceled := true } else y } else s, x.deps)

end State

namespace Official
open State

/-- `enqueue_core`, the lock held by `i`, whose frames are `fs`: a `sync` one runs here, without the lock. The lock stays with `i` otherwise. A dead one is
queued like any other, and dropped when a worker takes it; one that isn't for the queue is dropped at once (`run_task`). -/
def enqueue (s : State M L V) (i : Thr) (fs : List (Frame L)) (t : Tid) : Option (State M L V) := do
  let x ← s.tasks t
  if x.dead && !x.kind.isQueued then return (s.holds i).goes i fs else
  match x.kind with
  | .queued p =>
    let new := s.idle = 0 && s.made < s.max + s.lent
    let s := s.push p t
    return ((if new then s.spawns else s).holds i).goes i fs
  | .dedicated => return ((s.holds i).goes i fs).ownThread t
  | .sync =>
    let (s, l) ← s.begins t
    return s.frees.goes i (.runs (some t) l :: fs)

/-- One turn of `handle_finished`'s loop: that one drops those that have died. -/
def handsOne (s : State M L V) (i : Thr) (fs : List (Frame L)) (t : Tid) : Option (State M L V) :=
  if (s.tasks t).any (·.dead) then some ((s.holds i).goes i fs) else enqueue s i fs t

/-- The thread `i` has the lock and is done with what was above `fs`: a worker without a task looks at the queue, one in the middle of handing on keeps the
lock, and all others give it back. -/
def finish (s : State M L V) (i : Thr) (fs : List (Frame L)) : State M L V := match fs with
  | [] => { s.goes i [] with lock := if (s.threads i).any (·.worker) then some .looker else none }
  | .hands r :: fs => (s.goes i (.hands r :: fs)).holds i
  | fs => (s.goes i fs).frees

/-- After `enqueue_core` outside of `resolve_core`: the lock is given back, unless that has been done for a `sync` one. -/
def unlock (s : State M L V) (i : Thr) : State M L V := if s.lock = some (.thread i) then s.frees else s

/-- `add_dep`: `t2` waits for `t1`, or if that has ended, it can run. -/
def addDep (s : State M L V) (i : Thr) (fs : List (Frame L)) (t1 t2 : Tid) : Option (State M L V) := do
  let x ← s.tasks t1
  match x.val with
  | some _ => return unlock (← enqueue s i fs t2) i
  | none => return (s.setTask t1 { x with deps := t2 :: x.deps }).goes i fs

/-- What the thread `i` does next, if it can do anything. -/
def step (P : Prog M L V) (s : State M L V) (i : Thr) : Option (State M L V) := do
  let h ← s.threads i
  if let some ts := h.waits then
    -- `wait_for`, `wait_any`: told, it takes the lock, and goes on if there's a value
    if !(h.told && s.lock.isNone) then none else
    let got := ts.find? fun t => (s.tasks t).any (·.val.isSome)
    match got, h.frames with
    | none, _ => return s.setThread i { h with told := false }
    | some t, .runs c l :: fs => match P.act l, (s.tasks t).bind (·.val) with
      | .wait _ k, some v => return s.goes i (.runs c (k v) :: fs)
      | .waitAny _ k, _ => return s.goes i (.runs c (k t) :: fs)
      | _, _ => none
    | _, _ => none
  else match h.frames with
  | [] => none
  -- `resolve_core`'s loop, and what follows it
  | .hands (t :: rest) :: fs => if !s.mine i then none else handsOne s i (.hands rest :: fs) t
  | .hands [] :: fs => if !s.mine i then none else return finish s.tells i fs
  -- `run_task` with the lock again: the task may have died meanwhile
  | .looked t t1 l :: fs =>
    if s.lock.isSome then none else do
    let x ← s.tasks t
    if x.dead then return finish s i fs else
    return (s.setTask t { x with code := some (some t1, fun v => match v with | some v => P.give v | none => l) }).goes i (.adds t t1 :: fs)
  -- `add_dep`, and then the lock once more
  | .adds t t1 :: fs =>
    if s.lock.isSome then none else do
    let y ← s.tasks t1
    let s := if y.val.isNone then s.setTask t1 { y with deps := t :: y.deps } else s
    let comesBack := fs.isEmpty && h.worker
    let s' ← if y.val.isNone then some (s.goes i fs) else enqueue s i fs t
    return unlock { s' with back := if comesBack then s'.back + 1 else s'.back } i
  -- `spawn_dedicated_worker`'s thread: `run_task`, which finds it dead or lets it begin
  | .starts t :: fs =>
    if s.lock.isSome then none else do
    let x ← s.tasks t
    if x.dead then return finish s i fs else
    let (s, l) ← s.begins t
    return s.goes i (.runs (some t) l :: fs)
  | .runs c l :: fs => match P.act l with
    | .mem f => do let (m, l) ← f s.mem; return ({ s with mem := m } : State M L V).goes i (.runs c l :: fs)
    | .spawn kind code k =>
      if s.lock.isSome then none else
      let t := s.nextTask
      let s := ({ s with nextTask := t + 1 } : State M L V).setTask t { kind, code := some (none, fun _ => code) }
      return unlock (← enqueue s i (.runs c (k t) :: fs) t) i
    | .dep t1 kind code k => do
      -- (no program names a task that isn't there yet)
      let _ ← s.tasks t1
      if s.lock.isSome then none else
      let t := s.nextTask
      let s := ({ s with nextTask := t + 1 } : State M L V).setTask t { kind, code := some (some t1, fun v => match v with | some v => code v | none => k t) }
      addDep s i (.runs c (k t) :: fs) t1 t
    | .promise k => return (({ s with nextTask := s.nextTask + 1 } : State M L V).setTask s.nextTask { kind := .queued 0, promise := true }).goes i (.runs c (k s.nextTask) :: fs)
    | .resolve t v k =>
      -- (no Lean program can give a task a value that isn't a promise's)
      if !(s.tasks t).any (·.promise) then none else
      if (s.tasks t).any (·.val.isSome) then return s.goes i (.runs c k :: fs) else
      if s.lock.isSome then none else
      let (s, free) := s.stores t v
      return (s.holds i).goes i (.hands free :: .runs c k :: fs)
    | .peek t k => return s.goes i (.runs c (k ((s.tasks t).bind (·.val))) :: fs)
    | .wait t k => match (s.tasks t).bind (·.val) with
      | some v => return s.goes i (.runs c (k v) :: fs)
      | none =>
        if s.lock.isSome then none else
        let pool := match s.kindOf c with | some (.queued _) => true | _ => false
        let new := pool && s.idle = 0
        let s := s.setThread i { h with waits := some [t], lends := pool, told := false }
        return if new then s.spawns else s
    | .waitAny ts k => match ts.find? fun t => (s.tasks t).any (·.val.isSome) with
      | some t => return s.goes i (.runs c (k t) :: fs)
      | none => if s.lock.isSome then none else return s.setThread i { h with waits := some ts, told := false }
    | .phase t k => match s.tasks t with
      | none => none
      | some x => if x.val.isSome then return s.goes i (.runs c (k .finished) :: fs) else
        if s.lock.isSome then none else return s.goes i (.runs c (k (if x.code.isSome then .waiting else .running)) :: fs)
    | .cancel t k => match s.tasks t with
      | none => none
      | some x => if x.val.isSome then return s.goes i (.runs c k :: fs) else
        if s.lock.isSome then none else return (s.setTask t { x with canceled := true }).goes i (.runs c k :: fs)
    | .canceled k => return s.goes i (.runs c (k (c.isSome && (s.shut || (c.bind s.tasks).any (·.canceled)))) :: fs)
    | .drop t k => match s.tasks t with
      | none => none
      | some x => if s.lock.isSome then none else
        -- (one that's gone isn't dropped again)
        if x.val.isSome || x.dead then return s.goes i (.runs c k :: fs) else
        -- (its dependents die with it: their closures hold it)
        let s := s.setTask t { x with dead := true, canceled := true, code := none, deps := [] }
        return ({ s with tasks := fun d => (s.tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y } : State M L V).goes i (.runs c k :: fs)
    | .ret v => match c with
      | none => return s.goes i fs
      | some t =>
        if s.lock.isSome then none else
        if (s.tasks t).any (·.dead) then return finish s i fs else
        let (s', free) := s.stores t v
        return (s'.holds i).goes i (.hands free :: fs)
    | .retTask t1 => match c, (s.tasks t1).bind (·.val) with
      | none, _ => none
      | some t, some v =>
        if s.lock.isSome then none else
        if (s.tasks t).any (·.dead) then return finish s i fs else
        let (s', free) := s.stores t v
        return (s'.holds i).goes i (.hands free :: fs)
      | some t, none => return s.goes i (.looked t t1 l :: fs)
    | .shut k => if s.lock.isSome then none else return ({ s with shut := true } : State M L V).goes i (.runs c k :: fs)
    | .join k => if s.lock.isNone && s.allLeft && s.back = 0 && (List.range (s.nextTask + 1)).all (fun j => j == i || (s.threads j).isNone) then
        return s.goes i (.runs c k :: fs) else none

/-- A worker without a task has the lock and looks at the queue: it waits if there's nothing or enough of them are busy. As the process ends it leaves if there's nothing. -/
def looks (s : State M L V) : Option (State M L V) :=
  if s.lock ≠ some .looker then none else
  if !s.room then some s.frees else
  match s.first with
  | none => some s.leaves.frees
  | some (t, s) =>
    if (s.tasks t).any (·.dead) then some s else do
    let (s, l) ← s.begins t
    return (s.add t l true).frees

/-- One of the workers that wait at the queue wakes up. It has the lock then, and finds a task that it may take, or that the process ends. -/
def comes (s : State M L V) : Option (State M L V) :=
  if s.lock.isNone && 0 < s.idle && s.room && (s.first.isSome || s.shut) then some { s with lock := some .looker } else none

/-- A new worker has the lock for the first time: it's idle from now on, and looks at the queue in the same hold (`spawn_worker`'s thread). -/
def arrives (s : State M L V) : Option (State M L V) :=
  if s.lock.isNone && 0 < s.starting then some { s with starting := s.starting - 1, lock := some .looker } else none

/-- One whose `bind` waits has the lock again. -/
def returns (s : State M L V) : Option (State M L V) :=
  if s.lock.isNone && 0 < s.back then some { s with back := s.back - 1, lock := some .looker } else none

/-- Who moves. -/
inductive Who where
  | thread (i : Thr)
  | looker | idle | new | back

def moves (P : Prog M L V) (s : State M L V) : Who → Option (State M L V)
  | .thread i => step P s i
  | .looker => looks s
  | .idle => comes s
  | .new => arrives s
  | .back => returns s

end Official
end Tasks

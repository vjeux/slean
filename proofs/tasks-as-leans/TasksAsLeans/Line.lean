import TasksAsLeans.Official

/-!
# slean's task manager (`engines/slean-rt-core/src/task.rs`, spec 010 FR107, FR110)

What an end does with the queue and the workers is written down in a line in the same step in which the value is stored (`Entry`). Whoever takes the
manager's lock works the line off first, the oldest first. So nobody who has seen the value finds the queue without what that end did to it.

Here all that's done with the manager's lock held is one step: nobody sees anything of it in between, since who looks at the queue, a place or a task's
state takes the lock, and the values stored in between go through the line.

**How the code's steps are steps here.**
* The code works off all that stands in the line in one hold of the lock. Here each entry is a step of its own (`works`), with steps of others in between: that's more runs, not fewer.
* A thread that finds the lock free and the line empty does its entry at once, without writing it down (`ends_first`). Here it's written down and then worked off.
* Whoever waited and gave up its place has it back when the code gives the lock back, while newer entries may stand in the line (`Lock::unlock`). Here that's an entry of its own, behind all
  that the hold has worked off and before the newer ones (`ends`, `Entry.places`): only who has the lock looks at places, so nobody can tell. The waiter may go on as soon as that entry stands
  there, which is a little earlier than in the code.
* A queued task begins in the hold in which it's settled, and its worker comes for it later (`LTh.ready`). Which of slean's threads that is, whether it sleeps, and who wakes it isn't here: that one
  always comes is proved in `proofs/TaskWakeups.lean`. Nor is what's freed: `proofs/TaskOwnership.lean`.
* The workers that are counted are those that official Lean would have (`made`), not slean's threads.

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `Act.spawn` | `engines/slean-rt-core/src/task.rs` `TaskManager::starts` | `e5217205` |
| `Act.dep` | `engines/slean-rt-core/src/task.rs` `task_map_core_raw` | `7b139cc7` |
| `Act.dep` | `engines/slean-rt-core/src/task.rs` `task_bind_core_raw` | `9063083e` |
| `Act.dep`, `LFr.adds` | `engines/slean-rt-core/src/task.rs` `TaskManager::add_dep` | `7b18338d` |
| `Act.retTask`, `LFr.looked` | `engines/slean-rt-core/src/task.rs` `task_bind_fn1` | `ea0ccada` |
| `Act.ret`, `LFr.looked`, `LFr.adds` | `engines/slean-rt-core/src/task.rs` `TaskManager::run_one` | `26a7782a` |
| `LFr.starts` | `engines/slean-rt-core/src/task.rs` `TaskManager::spawn_dedicated_worker` | `458e9c4d` |
| `LFr.starts` | `engines/slean-rt-core/src/task.rs` `TaskManager::run_task` | `45b995f1` |
| `begins`, or it's dead | `engines/slean-rt-core/src/task.rs` `TaskManager::begin` | `088f435c` |
| `end_`, `upTo`, `through1` | `engines/slean-rt-core/src/task.rs` `TaskManager::step` | `b534b87d` |
| `depsOf`, `stores`: they're canceled with it | `engines/slean-rt-core/src/task.rs` `TaskManager::ready_of` | `b26d8360` |
| `end_`: the value and the entry are one step | `engines/slean-rt-core/src/task.rs` `TaskManager::ends_with` | `b70f0add` |
| `end_`: the same with the manager's lock held | `engines/slean-rt-core/src/task.rs` `TaskManager::ends_first` | `c584efe3` |
| `end_`: a `sync` one begins in that step | `engines/slean-rt-core/src/task.rs` `TaskManager::has_begun` | `1f7bf71f` |
| `Act.spawn`, `Act.wait`, `LFr.adds`: their entries | `engines/slean-rt-core/src/task.rs` `TaskManager::hands_in` | `919795c9` |
| `works` | `engines/slean-rt-core/src/task.rs` `TaskManager::work_off` | `9127241d` |
| `works`, `Act.shut`: `locked` and `shut` in one step | `engines/slean-rt-core/src/task.rs` `TaskManager::empties_the_line` | `93201482` |
| `works1` | `engines/slean-rt-core/src/task.rs` `TaskManager::does` | `666484be` |
| `hand` | `engines/slean-rt-core/src/task.rs` `TaskManager::places` | `73e6464e` |
| `hand`: it's queued | `engines/slean-rt-core/src/task.rs` `TaskManager::queue` | `bce6fcf4` |
| `hand`: it's queued; `one` | `engines/slean-rt-core/src/task.rs` `State::queue` | `9239f532` |
| `none_` | `engines/slean-rt-core/src/task.rs` `OfSession::looks` | `df6308f2` |
| `withTask`, `lent`, `spare` | `engines/slean-rt-core/src/task.rs` `State::count` | `7331b38f` |
| `goes`, `gives`: how a worker's task runs from now on | `engines/slean-rt-core/src/task.rs` `State::sits` | `0e189ef7` |
| `end_`: a worker has none any more | `engines/slean-rt-core/src/task.rs` `State::ends` | `788336f9` |
| `withTask`, `lent`, `queue`: they change by it | `engines/slean-rt-core/src/task.rs` `State::change` | `6a8f395e` |
| `starts`, `allLeave` | `engines/slean-rt-core/src/task.rs` `TaskManager::entry_ends` | `9c749459` |
| `starts` | `engines/slean-rt-core/src/task.rs` `TaskManager::settles_all` | `2a14f8c4` |
| `starts` | `engines/slean-rt-core/src/task.rs` `TaskManager::settles_next` | `9043f210` |
| `starts`, for an entry with `settle` | `engines/slean-rt-core/src/task.rs` `TaskManager::settle` | `263ea014` |
| `starts`: `room`, `first` | `engines/slean-rt-core/src/task.rs` `State::next` | `96277380` |
| `room` | `engines/slean-rt-core/src/task.rs` `State::has_seat` | `1ed31fcf` |
| `idle` | `engines/slean-rt-core/src/task.rs` `OfSession::has_worker_left` | `6d52ea0f` |
| `first` | `engines/slean-rt-core/src/task.rs` `State::first_of` | `e4186f26` |
| `first` | `engines/slean-rt-core/src/task.rs` `State::take` | `78425928` |
| `first`, as the process ends | `engines/slean-rt-core/src/task.rs` `State::first_at_the_end` | `95b0e0fe` |
| `allLeave` | `engines/slean-rt-core/src/task.rs` `State::idle_ones_leave` | `6c5f3f40` |
| `Act.wait` | `engines/slean-rt-core/src/task.rs` `Borrowed::task_get` | `12c56c6e` |
| `Act.wait` | `engines/slean-rt-core/src/task.rs` `TaskManager::wait_for` | `bc48a0e5` |
| `Entry.waits` | `engines/slean-rt-core/src/task.rs` `TaskManager::begins_to_wait` | `3de01634` |
| `Entry.waits` | `engines/slean-rt-core/src/task.rs` `State::gets` | `57c7eea1` |
| `Act.waitAny` | `engines/slean-rt-core/src/task.rs` `TaskManager::wait_any` | `cf1a0df7` |
| `tells`, for those whose own end wasn't through | `engines/slean-rt-core/src/task.rs` `TaskManager::takes_waited` | `eaf7b391` |
| `ends`, `Entry.places` | `engines/slean-rt-core/src/task.rs` `Lock::unlock` | `31043644` |
| `ends`, `gives` | `engines/slean-rt-core/src/task.rs` `Later::before_unlock` | `e6a49a8e` |
| `gives` | `engines/slean-rt-core/src/task.rs` `State::back` | `cc1e00f0` |
| `told`: it goes on | `engines/slean-rt-core/src/task.rs` `Later::now` | `d975862f` |
| `Act.phase` | `engines/slean-rt-core/src/task.rs` `Borrowed::io_get_task_state_core` | `1a27b901` |
| `Act.phase` | `engines/slean-rt-core/src/task.rs` `TaskManager::get_task_state` | `4ac92d8e` |
| `Act.phase`, `Act.drop`: `locked` | `engines/slean-rt-core/src/task.rs` `TaskManager::owes` | `a0fbc4e2` |
| `Act.phase`, `Act.drop`: `locked` | `engines/slean-rt-core/src/task.rs` `TaskManager::see_ends_through` | `7e12d7f8` |
| `Act.cancel` | `engines/slean-rt-core/src/task.rs` `Borrowed::io_cancel_core` | `1c6f56aa` |
| `Act.cancel` | `engines/slean-rt-core/src/task.rs` `TaskManager::cancel` | `fb4770fb` |
| `Act.canceled` | `engines/slean-rt-core/src/task.rs` `lean_io_check_canceled_core` | `ba2800f0` |
| `Act.canceled`: `shut` | `engines/slean-rt-core/src/task.rs` `TaskManager::shutting_down` | `0910c5cf` |
| `Act.drop` | `engines/slean-rt-core/src/task.rs` `TaskManager::deactivate_task` | `a4ab5826` |
| `Act.drop` | `engines/slean-rt-core/src/task.rs` `TaskManager::deactivate_task_core` | `41ab2d81` |
| `Act.promise` | `engines/slean-rt-core/src/task.rs` `io_promise_new_raw` | `88130e09` |
| `Act.resolve` | `engines/slean-rt-core/src/task.rs` `TaskManager::resolve` | `6cf6b807` |
| `Act.resolve`, of a promise that nobody holds any more | `engines/slean-rt-core/src/task.rs` `deactivate_promise` | `413dea67` |
| `Act.shut`, `Act.join` | `engines/slean-rt-core/src/task.rs` `TaskManager::shutdown` | `c103253e` |
-/

namespace Tasks

/-- What an end does once somebody has the manager's lock. -/
structure Entry where
  /-- These are queued, or have threads of their own. -/
  free : List Tid
  /-- A worker has ended its task: its next one is settled. -/
  settle : Bool
  /-- A worker's task has begun to wait and has given up its place: that's done before the end of the one that it waits for, which stands behind it. -/
  waits : Bool := false
  /-- The rest of a `bind`, handed in by its own thread since the inner task ended meanwhile: queued even if it's dead by then, as `add_dep` does it. -/
  late : Bool := false
  /-- That many who waited have their places back. Whoever has the lock gives them back as the last thing he does with it, and more may stand in the line by then: so
  they come behind all that he has worked off, and before that. (Until then their places count as lent: `returning`.) -/
  places : Nat := 0

inductive LFr (L : Type) where
  | runs (t : Option Tid) (l : L)
  /-- These are left to be handed on. -/
  | hands (rest : List Tid)
  /-- The code of `t`, a `bind`'s, gave the task `t1`, which had no value yet; -/
  | looked (t t1 : Tid) (l : L)
  /-- and `t` has the rest of its code, and is about to wait for `t1`. -/
  | adds (t t1 : Tid)
  /-- The thread that `t` has for itself, which hasn't got to it yet: `t` hasn't begun. -/
  | starts (t : Tid)

structure LTh (L : Type) where
  frames : List (LFr L)
  /-- A standard worker with a task of the queue, whose end hasn't been handed in. -/
  worker : Bool := false
  waits : Option (List Tid) := none
  lends : Bool := false
  told : Bool := false
  ready : Bool := true
  /-- (Nothing of slean's: for the proof alone. It waits without having given up a place, and will for good: so official Lean's thread has asked, too.) -/
  asked : Bool := false

structure LSt (M L V : Type) where
  mem : M
  tasks : Tid → Option (Task L V) := fun _ => none
  nextTask : Tid := 0
  threads : Thr → Option (LTh L) := fun _ => none
  queue : Nat → List Tid := fun _ => []
  max : Nat
  shut : Bool := false
  line : List Entry := []
  /-- How many workers official Lean would have made by now. -/
  made : Nat := 0
  /-- Workers whose `bind` waits for its inner task now, and who come for the lock. -/
  back : Nat := 0

variable {M L V : Type}

namespace LSt
variable (s : LSt M L V)

def setTask (t : Tid) (x : Task L V) : LSt M L V := { s with tasks := upd s.tasks t (some x) }
def setThread (i : Thr) (h : LTh L) : LSt M L V := { s with threads := upd s.threads i (some h) }
/-- (`worker`: whether it still is one.) -/
def goesAs (i : Thr) (fs : List (LFr L)) (worker : Bool) : LSt M L V :=
  { s with threads := upd s.threads i (if fs.isEmpty then none else some { frames := fs, worker }) }
def isWorker (i : Thr) : Bool := (s.threads i).any (·.worker)
def goes (i : Thr) (fs : List (LFr L)) : LSt M L V := s.goesAs i fs (s.isWorker i)
/-- The thread for the task `t`, a worker's that comes for it later. -/
def add (t : Tid) (l : L) (worker : Bool) (ready : Bool := true) : LSt M L V :=
  { s with threads := upd s.threads (t + 1) (some { frames := [.runs (some t) l], worker, ready }) }
/-- The task `t` has a thread for itself. -/
def ownThread (t : Tid) : LSt M L V := { s with threads := upd s.threads (t + 1) (some { frames := [.starts t] }) }
def kindOf (t : Option Tid) : Option Kind := t.bind fun t => (s.tasks t).map (·.kind)
def pool (t : Option Tid) : Bool := match s.kindOf t with | some (.queued _) => true | _ => false
/-- The workers whose task has ended, but whose end is still in the line: until then they count as busy. -/
def coming : Nat := (s.line.filter (·.settle)).length
/-- The workers who have begun to wait, and whose place isn't given up yet for those who have the manager's lock. -/
def leaving : Nat := (s.line.filter (·.waits)).length
/-- The places that come back for those who have the manager's lock once they get there in the line. -/
def returning : Nat := (s.line.map (·.places)).sum
def count (p : LTh L → Bool) : Nat := ((List.range (s.nextTask + 1)).filter fun i => (s.threads i).any p).length
def lent : Nat := s.count (·.lends) + s.returning - s.leaving
def withTask : Nat := s.count (·.worker) + s.back + s.coming
def busy : Nat := s.count (fun h => h.worker && !h.lends) + s.back + s.coming + s.leaving
def idle : Nat := s.made - s.withTask
/-- One more is made, where official Lean's `spawn_worker` makes one. -/
def one (new : Bool) (most : Nat) : LSt M L V := if new && !s.shut && s.made < most then { s with made := s.made + 1 } else s
def room : Bool := s.shut || s.busy < s.max + s.returning
def first : Option (Tid × LSt M L V) :=
  [8, 7, 6, 5, 4, 3, 2, 1, 0].findSome? fun p => match s.queue p with
    | [] => none
    | t :: ts => some (t, { s with queue := upd s.queue p ts })
/-- How many tasks are in the queue. -/
def queued : Nat := ([8, 7, 6, 5, 4, 3, 2, 1, 0].map fun p => (s.queue p).length).sum
def begins (t : Tid) : Option (LSt M L V × L) := do
  let x ← s.tasks t
  let (from_, c) ← x.code
  return (s.setTask t { x with code := none }, c (from_.bind fun f => (s.tasks f).bind (·.val)))
def stores (t : Tid) (v : V) : LSt M L V := match s.tasks t with
  | none => s
  | some x =>
    let s := s.setTask t { x with val := some v, deps := [], code := none }
    if x.canceled then { s with tasks := fun d => (s.tasks d).map fun y => if x.deps.contains d then { y with canceled := true } else y } else s
def depsOf (t : Tid) : List Tid := (s.tasks t).elim [] (·.deps)
def has (t : Tid) : Bool := (s.tasks t).any (·.val.isSome)
def isSync (t : Tid) : Bool := (s.tasks t).any fun x => !x.dead && x.kind == .sync

/-- An end is through (`notify_all`): those who wait for one that has its value go on, but for those who gave up their places. -/
def tells (does : Bool := true) : LSt M L V :=
  if does then { s with threads := fun i => (s.threads i).map fun h => if h.waits.any (·.any s.has) then { h with told := true } else h } else s
/-- The same for an end that isn't through: only those who gave up no place. -/
def tellsEarly (does : Bool) : LSt M L V :=
  if does then { s with threads := fun i => (s.threads i).map fun h => if h.waits.any (·.any s.has) && !h.lends then { h with told := true } else h } else s
/-- The lock is given back: these have their places back, and go on. -/
def gives : LSt M L V := { s with threads := fun i => (s.threads i).map fun h => if h.told then { h with lends := false } else h }
/-- How many of them there are. -/
def due : Nat := s.count fun h => h.told && h.lends

/-- One that isn't `sync` is queued, or has a thread of its own; a dead one is dropped, but see `Entry.late`. `new`: no worker was idle when this entry's turn came. -/
def hand (new : Bool) (t : Tid) (late : Bool := false) : LSt M L V := match s.tasks t with
  | none => s
  | some x => if x.dead && !(late && x.kind.isQueued) then s else match x.kind with
    | .queued p => { s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) }
    -- (one that lives has its closure as long as it hasn't begun)
    | .dedicated => if x.code.isSome then s.ownThread t else s
    -- (none of these stands in the line)
    | .sync => s

/-- With nothing queued as the process ends, all of official Lean's workers that have no task leave for good. -/
def allLeave : LSt M L V := if s.shut then { s with made := min s.made s.withTask } else s

/-- What official Lean has idle workers for starts, at the end of each entry. -/
def starts : LSt M L V := go s.queued s
where go : (fuel : Nat) → LSt M L V → LSt M L V
  | 0, s => s.allLeave
  | n + 1, s => if s.idle = 0 || !s.room then s else match s.first with
    | none => s.allLeave
    | some (t, s) => if (s.tasks t).any (·.dead) then go n s else match s.begins t with
      | some (s, l) => go n (s.add t l true false)
      | none => s

/-- Whether no worker is idle as an entry's turn comes; `ends`: the one that has the lock is at its task's end, and isn't yet. -/
def none_ (ends : Bool) : Bool := s.made ≤ s.withTask + ends.toNat

/-- One that begins to wait: official Lean's `wait_for` makes one more worker where none is idle, without a limit. -/
def spare (new : Bool) (e : Entry) : LSt M L V := if e.waits then s.one new (s.made + 1) else s

/-- One entry; what comes after it is still in the line. -/
def works1 (e : Entry) : LSt M L V :=
  let new := s.none_ e.settle
  let s := s.spare new e
  let s := e.free.foldl (fun s t => s.hand new t e.late) s
  s.starts

/-- The manager's lock is taken: the line is worked off. Whoever does that ends its hold with `gives`. -/
def locked : LSt M L V := go s.line s
where go : List Entry → LSt M L V → LSt M L V
  | [], s => s
  | e :: es, s => go es (({ s with line := es } : LSt M L V).works1 e)

/-- One whose `bind` waits is there again, and says so like an end that sets nothing free. -/
def turns : LSt M L V := { s with back := s.back - 1, line := s.line ++ [{ free := [], settle := true }] }

end LSt

namespace Line
open LSt

/-- What's left of an end and of those around it, a list each, and the frames below. -/
def left : List (LFr L) → List (List Tid) × List (LFr L)
  | .hands r :: fs => let (r', fs) := left fs; (r :: r', fs)
  | fs => ([], fs)

/-- Whether the first of these is through before a `sync` one runs: then those who wait go on (`notify_all`). -/
def through1 (s : LSt M L V) (lists : List (List Tid)) : Bool := match lists with
  | [] => false
  | l :: _ => l.all fun t => !s.isSync t

/-- What can be handed on before a `sync` one runs, and that one with what's left after it, a list for each end. -/
def upTo (s : LSt M L V) : List (List Tid) → List Tid × Option (Tid × List (List Tid))
  | [] => ([], none)
  | l :: ls => match l.span fun t => !s.isSync t with
    | (now, t :: rest) => (now, some (t, rest :: ls))
    | (now, []) => let (now', r) := upTo s ls; (now ++ now', r)

/-- The task `t` ends with `v`, or (`none`) without one; the thread goes on with `fs`. In one step for all others the value is there, what can be handed on up to the next `sync` one stands in the
line, and that one begins. (An end with nothing to do for others writes nothing down.) -/
def end_ (s : LSt M L V) (i : Thr) (fs : List (LFr L)) (t : Tid) (v : Option V) : Option (LSt M L V) :=
  let fs := if v.isSome then .hands (s.depsOf t) :: fs else fs
  let store (s : LSt M L V) := match v with | some v => s.stores t v | none => s
  let (lists, below) := left fs
  let (now, rest) := upTo s lists
  let tell := through1 s lists
  match rest with
  | some (t, rest) => do
    let (s, l) ← (store s).begins t
    let fs := .runs (some t) l :: (rest.map .hands ++ below)
    let s := if now.isEmpty then s.goes i fs else ({ s with line := s.line ++ [{ free := now, settle := false }] } : LSt M L V).goes i fs
    return (s.tells tell).tellsEarly true
  | none =>
    let settle := below.isEmpty && s.isWorker i
    let still := s.isWorker i && !settle
    if now.isEmpty && !settle then some (((store s).goesAs i below still).tells tell) else
    some ((({ store s with line := s.line ++ [{ free := now, settle }] } : LSt M L V).goesAs i below still).tells tell)

def step (P : Prog M L V) (s : LSt M L V) (i : Thr) : Option (LSt M L V) := do
  let h ← s.threads i
  -- the worker has come for its task
  if !h.ready && h.waits.isNone then return s.setThread i { h with ready := true } else
  if let some ts := h.waits then
    if !h.told || h.lends then none else
    match ts.find? s.has, h.frames with
    | some t, .runs c l :: fs => match P.act l, (s.tasks t).bind (·.val) with
      | .wait _ k, some v => return s.goes i (.runs c (k v) :: fs)
      | .waitAny _ k, _ => return s.goes i (.runs c (k t) :: fs)
      | _, _ => none
    | _, _ => none
  else match h.frames with
  | [] => none
  | .hands r' :: fs => end_ s i (.hands r' :: fs) 0 none
  | .looked t t1 l :: fs => do
    let x ← s.tasks t
    if x.dead then end_ s i fs t none else
    return (s.setTask t { x with code := some (some t1, fun v => match v with | some v => P.give v | none => l) }).goes i (.adds t t1 :: fs)
  | .adds t t1 :: fs => do
    let y ← s.tasks t1
    let last := fs.isEmpty && h.worker
    if y.val.isNone then return { (s.setTask t1 { y with deps := t :: y.deps }).goes i fs with back := if last then s.back + 1 else s.back } else
    if s.isSync t then do let (s, l) ← s.begins t; return s.goes i (.runs (some t) l :: fs) else
    return ({ s with line := s.line ++ [{ free := [t], settle := last, late := true }] } : LSt M L V).goesAs i fs (h.worker && !last)
  -- (it takes the closure out of the task in one step, without the manager's lock)
  | .starts t :: fs => do
    let x ← s.tasks t
    if x.dead then end_ s i fs t none else
    let (s, l) ← s.begins t
    return s.goes i (.runs (some t) l :: fs)
  | .runs c l :: fs => match P.act l with
    | .mem f => do let (m, l) ← f s.mem; return ({ s with mem := m } : LSt M L V).goes i (.runs c l :: fs)
    -- a new task is handed in like those that an end sets free
    | .spawn kind code k =>
      let t := s.nextTask
      let s := ({ s with nextTask := t + 1 } : LSt M L V).setTask t { kind, code := some (none, fun _ => code) }
      if kind == .sync then do let (s, l) ← s.begins t; return s.goes i (.runs (some t) l :: .runs c (k t) :: fs) else
      return ({ s with line := s.line ++ [{ free := [t], settle := false }] } : LSt M L V).goes i (.runs c (k t) :: fs)
    | .dep t1 kind code k =>
      let t := s.nextTask
      let x ← s.tasks t1
      let new : Task L V := { kind, code := some (some t1, fun v => match v with | some v => code v | none => k t) }
      if x.val.isNone then return ((({ s with nextTask := t + 1 } : LSt M L V).setTask t new).setTask t1 { x with deps := t :: x.deps }).goes i (.runs c (k t) :: fs) else
      let s := ({ s with nextTask := t + 1 } : LSt M L V).setTask t new
      if kind == .sync then do let (s, l) ← s.begins t; return s.goes i (.runs (some t) l :: .runs c (k t) :: fs) else
      return ({ s with line := s.line ++ [{ free := [t], settle := false }] } : LSt M L V).goes i (.runs c (k t) :: fs)
    | .promise k => return (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind := .queued 0, promise := true }).goes i (.runs c (k s.nextTask) :: fs)
    | .resolve t v k => if !(s.tasks t).any (·.promise) then none else if s.has t then return s.goes i (.runs c k :: fs) else end_ s i (.runs c k :: fs) t (some v)
    | .peek t k => return s.goes i (.runs c (k ((s.tasks t).bind (·.val))) :: fs)
    | .wait t k => match (s.tasks t).bind (·.val) with
      | some v => return s.goes i (.runs c (k v) :: fs)
      | none =>
        -- (who has no place to give up notes itself with the task, and needs no lock of the manager's)
        if !s.pool c then return s.setThread i { h with waits := some [t], lends := false, told := false } else
        -- who has one says so in the line, with `t`'s lock held: so it stands there before the end of `t`
        return ({ s with line := s.line ++ [{ free := [], settle := false, waits := true }] } : LSt M L V).setThread i { h with waits := some [t], lends := true, told := false }
    | .waitAny ts k => match ts.find? s.has with
      | some t => return s.goes i (.runs c (k t) :: fs)
      | none => return s.setThread i { h with waits := some ts, told := false }
    | .phase t k => do
      if s.has t then return s.goes i (.runs c (k .finished) :: fs) else
      let x ← s.tasks t
      -- one that has begun runs, whatever is in the line
      if x.code.isNone then return s.goes i (.runs c (k .running) :: fs) else
      let s := s.locked
      let x ← s.tasks t
      return (s.goes i (.runs c (k (if x.code.isSome then .waiting else .running)) :: fs)).gives
    | .cancel t k => do
      let x ← s.tasks t
      if x.val.isSome then return s.goes i (.runs c k :: fs) else return (s.setTask t { x with canceled := true }).goes i (.runs c k :: fs)
    | .canceled k => return s.goes i (.runs c (k (c.isSome && (s.shut || (c.bind s.tasks).any (·.canceled)))) :: fs)
    | .drop t k => do
      let x ← s.tasks t
      if x.val.isSome || x.dead then return s.goes i (.runs c k :: fs) else
      let dies (s : LSt M L V) (x : Task L V) : LSt M L V :=
        let s := s.setTask t { x with dead := true, canceled := true, code := none, deps := [] }
        ({ s with tasks := fun d => (s.tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y } : LSt M L V).goes i (.runs c k :: fs)
      -- one that has begun, or a promise, isn't in the line
      if x.code.isNone then return dies s x else
      let s := s.locked
      let x ← s.tasks t
      return (dies s x).gives
    | .ret v => match c with
      | none => return s.goes i fs
      | some t => end_ s i fs t (if (s.tasks t).any (·.dead) then none else some v)
    | .retTask t1 => match c, (s.tasks t1).bind (·.val) with
      | none, _ => none
      | some t, some v => end_ s i fs t (if (s.tasks t).any (·.dead) then none else some v)
      | some t, none => return s.goes i (.looked t t1 l :: fs)
    | .shut k => return (({ s.locked with shut := true } : LSt M L V).goes i (.runs c k :: fs)).starts.gives
    | .join k =>
      let s := s.locked
      if s.made = 0 && s.back = 0 && (List.range (s.nextTask + 1)).all (fun j => j == i || (s.threads j).isNone) then return (s.goes i (.runs c k :: fs)).gives else none

/-- One whose `bind` waits is there again: that stands in the line. -/
def returns (s : LSt M L V) : Option (LSt M L V) := if 0 < s.back then some s.turns else none

/-- Somebody works the line off, one entry of it. -/
def works (s : LSt M L V) : Option (LSt M L V) := match s.line with
  | [] => none
  | e :: es => some (({ s with line := es } : LSt M L V).works1 e)

/-- Those who have waited and are told have their places back, whatever is in the line: that's done behind it. -/
def ends (s : LSt M L V) : Option (LSt M L V) :=
  if 0 < s.due then some { s.gives with line := s.line ++ [{ free := [], settle := false, places := s.due }] } else none

inductive Who where
  | thread (i : Thr)
  | back | line | gives

def moves (P : Prog M L V) (s : LSt M L V) : Who → Option (LSt M L V)
  | .thread i => step P s i
  | .back => returns s
  | .line => works s
  | .gives => ends s

end Line
end Tasks

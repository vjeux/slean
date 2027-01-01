/-!
# When a task's memory is freed (`engines/slean-rt-core/src/task.rs`, `task_queue.rs`, spec 010 FR54, FR86, spec 044 FR39)

Every unfinished task has a lock of its own ([`lock_of`]), and several threads can hold the same task at once: one runs it
or has it in a list or a queue, another drops its last reference, a third ends the task that it waits for. Who of them
frees it? This file has the protocol as the code has it, for any number of tasks, threads and steps, and proves that

1. a task is freed once at most, and then nobody has it any more: no list, no queue, no thread that runs it, creates it or
   puts it away, no reference (`no_use_after_free`);
2. one that isn't freed is somebody's (`no_task_is_lost`);
3. a task gets its value once, and what waited for it runs only then (`one_value`, `runs_after_what_it_waits_for`);
4. in a list that a dying task leaves, everybody is dead or abandoned, so that they can be freed without a look
   (`who_dies_with_the_task_it_waits_for`).

## What a step is

The code between taking a task's lock and giving it back is one step: what it reads and writes of a task (`m_head_dep`,
`m_deleted`, `m_imp`) is read and written only with that task's lock held (T3 in task.rs). A closure is also taken without
it, by one atomic exchange, as is said below. `m_value` is also read without it, with `Acquire`; it's stored once, with
`Release`, as the last thing that the ending thread does to the task. So a thread that finds a value there finds the task finished, and what it does with it, freeing it included, comes after
all that the ending thread did. One that finds none asks again with the lock held: only that second answer decides, and the
model has only it. Threads aren't named: what a thread is about to do with a task is
that task's `place`, or `dying`. Two threads at one task are two of these at once.

A reference count is 0 exactly when nobody holds a reference: that's taken as given, and `dies` says who holds one.

| code | step |
|---|---|
| `alloc_task`, from `lean_task_spawn_core` | `spawn` |
| `task_map_core_raw`, `task_bind_core_raw` | `spawnOn` |
| `alloc_task_value`, from `lean_task_pure` | `pure` |
| `io_promise_new_raw` | `promiseNew` |
| `lean_inc_ref`, `lean_dec_ref` of a task, `io_promise_result_opt` | `dup`, `ask`, `drop` |
| `add_dep`, where `t1` has no value; where it has one | `link`; `linkLate` |
| the same from `run_one`, with the rest of a `bind` | `linkNested`; `linkNestedLate` |
| `starts`, `ready_of`, `hands_on`, `Queue::hands`, `leave_over`: it's on its way to a queue, or in one, and whoever draws its place has it | `handOn` |
| `begin`: takes the closure, dead by now or not | `run` |
| `step`: takes the closure of a `sync` one, with `BEGINS` in its place; `has_begun` | `begin`; `hasBegun` |
| `step`, where the system refuses the thread of `run_beside_the_loop` | `givesBack` |
| `never_runs`, where the closure is gone, or the session is stuck, or whoever draws the place of one that died there (`was_killed`): dead; abandoned | `neverRuns`; `neverRunsAbandoned` |
| `take_value` (`task_map_fn`, `task_bind_fn1`, `task_bind_fn2`) | `consume` |
| `run_one`: what `m_keep_alive` held | `letGo` |
| `step` with a value; dead | `finish`; `finishDead`, `freeRan` |
| `run_one` with a continuation (`BIND_CONT`): kept; dead | `bindOn`; `finishDead`, `freeRan` |
| `resolve` (`io_promise_resolve`, `deactivate_promise`), by `step` | `resolvePromise` |
| `deactivate_promise`: its reference to the task | `promiseGone` |
| the last `lean_dec_ref`: `deactivate_task` begins | `dies` |
| `deactivate_task`, where there is a value | `dieDone` |
| `deactivate_task_core`; of an `UNLINKED` one | `dieDead`; `dieUnlinked` |
| `deactivate_task_core` of a queued task that somebody has claimed (`Queue::kills` says so): its closure stays | `dieClaimed` |
| the closure that `deactivate_task_core` or `gives_up` took out is released: by `del` (FR102); with what the session held | `release` |
| `deactivate_task_core`: each dependent; an `ABANDONED` one | `bury`; `buryAbandoned` |
| `abandon_tasks`, and `comes_too_late` for one that somebody has just found able to run, both by `gives_up`: only once the session is over, so none of its tasks is being made, queued or at work, and none ever is from then on (LifeInOneWord.lean, `nobody_lets_go_before`, `it_stays_over`) | `abandon` |

A closure is taken without the task's lock where the task is in no list (`begin`): it's one atomic exchange, as is its death's, so one of the two has
it. That's why `run` and `begin` ask for the closure and not whether the task lives.
From then until it's run the closure lies in the task's second word, `m_next_dep` (`Begun`), and nobody else takes it from there: the task is in no
list, and its death takes only what `m_closure` holds. Others may still ask there where in its queue it is (`is_where`), and find that it's in none: an
address has its lowest bits clear.

Not here: the order of the queues and the number of threads (spec 010 FR37, FR47, FR58), a session that is stuck, whose
tasks stay where they are for good (spec 044 FR10), a process without a task manager, and whether everything ends.

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `spawn` | `engines/slean-rt-core/src/task.rs` `alloc_task` | `4b401acb` |
| `spawnOn` | `engines/slean-rt-core/src/task.rs` `task_map_core_raw` | `7b139cc7` |
| `spawnOn` | `engines/slean-rt-core/src/task.rs` `task_bind_core_raw` | `9063083e` |
| `pure` | `engines/slean-rt-core/src/task.rs` `alloc_task_value` | `4b585238` |
| `promiseNew` | `engines/slean-rt-core/src/task.rs` `io_promise_new_raw` | `e78b0948` |
| `link`, `linkLate`, `linkNested`, `linkNestedLate` | `engines/slean-rt-core/src/task.rs` `TaskManager::add_dep` | `7b18338d` |
| `handOn` | `engines/slean-rt-core/src/task.rs` `TaskManager::starts` | `d24d9458` |
| `handOn`: a list becomes one of those that can run | `engines/slean-rt-core/src/task.rs` `TaskManager::ready_of` | `00ce2f93` |
| `handOn` | `engines/slean-rt-core/src/task.rs` `TaskManager::leave_over` | `70e97c11` |
| `handOn` | `engines/slean-rt-core/src/task.rs` `TaskManager::goes` | `21fa536e` |
| `handOn` | `engines/slean-rt-core/src/task.rs` `TaskManager::hands_on` | `efda36cb` |
| `handOn`: it's in the queue, and says where | `engines/slean-rt-core/src/task_queue.rs` `Queue::hands` | `fc4fae25` |
| whoever draws a place has its task: so has each only one | `engines/slean-rt-core/src/task_queue.rs` `Queue::draws` | `60bd4ff6` |
| the same | `engines/slean-rt-core/src/task_queue.rs` `Queue::read` | `f2f8ed4d` |
| the same; whoever died there is his to free | `engines/slean-rt-core/src/task_queue.rs` `Queue::takes` | `e741e28b` |
| `neverRuns`: a dead one's place is drawn, and one thread alone reads it: whoever takes the list of these with the queue's lock held | `engines/slean-rt-core/src/task_queue.rs` `Queue::is_gone` | `e34dab7f` |
| the same for all that's left there, once nobody has the queue any more | `engines/slean-rt-core/src/task_queue.rs` `Queue::drop` | `2f639275` |
| `dieDead`, `dieClaimed`: whether it's claimed is asked in the step that takes the closure | `engines/slean-rt-core/src/task_queue.rs` `Queue::kills` | `473687b8` |
| `neverRuns`: whoever has drawn its place frees it | `engines/slean-rt-core/src/task.rs` `was_killed` | `3abc415e` |
| `run` | `engines/slean-rt-core/src/task.rs` `TaskManager::begin` | `c44ef751` |
| `runs`: where the closure lies until it's run | `engines/slean-rt-core/src/task.rs` `Begun::new` | `07760446` |
| `begin`, `finish`, `finishDead`, `freeRan`, `resolvePromise` | `engines/slean-rt-core/src/task.rs` `TaskManager::step` | `c68deda8` |
| `hasBegun` | `engines/slean-rt-core/src/task.rs` `TaskManager::has_begun` | `1f7bf71f` |
| `givesBack` | `engines/slean-rt-core/src/task.rs` `TaskManager::has_no_thread` | `cb443ac2` |
| `givesBack` (Lean 4.37's event loop: the thread says before each task which ends of processes the callbacks know of, two numbers of its own) | `engines/slean-rt-core/src/task.rs` `TaskManager::run_beside_the_loop` | `fd379545` |
| `neverRuns`, `neverRunsAbandoned` | `engines/slean-rt-core/src/task.rs` `TaskManager::never_runs` | `e58be8cd` |
| `consume` | `engines/slean-rt-core/src/task.rs` `take_value` | `dc62fcfc` |
| `letGo`, `bindOn`, `finishDead`, `freeRan` | `engines/slean-rt-core/src/task.rs` `TaskManager::run_one` | `f19854fe` |
| `resolvePromise` | `engines/slean-rt-core/src/task.rs` `TaskManager::resolve` | `4eaff23a` |
| `promiseGone`, `resolvePromise` | `engines/slean-rt-core/src/task.rs` `deactivate_promise` | `413dea67` |
| `dies`, `dieDone` | `engines/slean-rt-core/src/task.rs` `TaskManager::deactivate_task` | `f4f163aa` |
| `dieDead`, `dieUnlinked`, `bury`, `buryAbandoned` | `engines/slean-rt-core/src/task.rs` `TaskManager::deactivate_task_core` | `41ab2d81` |
| `abandon`: each task that's found in the table, with its lock held | `engines/slean-rt-core/src/task.rs` `abandon_tasks` | `9e781b66` |
| `abandon` | `engines/slean-rt-core/src/task.rs` `gives_up` | `627dafd8` |
| `abandon` unless that was done, then `neverRunsAbandoned`; `neverRuns` where it's dead | `engines/slean-rt-core/src/task.rs` `TaskManager::comes_too_late` | `f25bc525` |
| who goes to a queue is counted before, and whoever isn't is `comes_too_late`'s | `engines/slean-rt-core/src/task.rs` `Ready::now` | `9d331c89` |
| whether a task is there still, at an address that was found before, is asked with that address' lock held | `engines/slean-rt-core/src/session.rs` `is_of` | `b6ff4385` |
| `freed` | `engines/slean-rt-core/src/task.rs` `free_dead` | `fbdde803` |
| `freed` | `engines/slean-rt-core/src/task.rs` `free_task` | `e425ee97` |
-/

namespace TaskOwnership

set_option maxHeartbeats 4000000

abbrev Id := Nat

/-- Who has an unfinished task, but for its references. -/
inductive Place where
  /-- There is no such task yet. -/
  | none
  /-- `map` or `bind` made it and is in `add_dep(p, t)`; the reference that it returns is still its own. -/
  | creating (p : Id)
  /-- Some thread has it, and is about to queue it or to begin it: new, or out of the list of a task that ended. -/
  | hand
  /-- It is in a queue, or a thread is about to `run_task` it. -/
  | ready
  /-- Its closure runs, or is with the one who has it for whoever is to run it. -/
  | runs
  /-- The thread that ran it found it dead, and is about to free it. -/
  | ran
  /-- `run_one` put the rest of a `bind` into it and is in `add_dep(n, t)`, with a reference to `n` of its own. -/
  | binds (n : Id)
  /-- It is in the list of the unfinished task `p`. -/
  | list (p : Id)
  /-- It is in the list that a thread took from a task that died. -/
  | buried
  /-- A promise's task, which nobody runs. -/
  | promise
  /-- Nobody has it: it has its value, or it was abandoned and is in no list any more. -/
  | over
  deriving DecidableEq

/-- `m_deleted`: 0, `DELETED`, `ABANDONED`, `UNLINKED`. -/
inductive Mark where
  | alive | dead | abandoned | unlinked
  deriving DecidableEq

/-- Where the closure that was made with a task, or its continuation, is: in the imp; taken out by the thread that runs it (or that has it for the
worker that's to run it), and while the end that has set it free isn't stored yet, with `BEGINS` in its place; or taken out by the thread that is
about to release it. -/
inductive Code where
  | none | imp | begins | run | loose
  deriving DecidableEq

structure Task where
  place : Place := .none
  mark : Mark := .alive
  value : Bool := false
  /-- How often a value was stored. -/
  stores : Nat := 0
  code : Code := .none
  /-- The task to which that closure holds a reference. -/
  holds : Option Id := none
  /-- The references that threads and objects hold otherwise. -/
  users : Nat := 0
  /-- The task's own reference to itself (`m_keep_alive`). -/
  self : Bool := false
  /-- Its promise is there, which holds a reference. -/
  promised : Bool := false
  /-- Its last reference has gone. -/
  gone : Bool := false
  /-- A thread is in `deactivate_task(t)`. -/
  dying : Bool := false
  /-- How often its memory was freed. -/
  freed : Nat := 0

abbrev State := Id → Task

def State.init : State := fun _ => {}

/-- `s` with the task `t` as `x`. -/
def set (s : State) (t : Id) (x : Task) : State := fun i => if i = t then x else s i

/-- `s` with the task `t` as `x`, and everybody in its list at `to` (`t` too, if it waits for itself). -/
def leave (s : State) (t : Id) (x : Task) (to : Place) : State := fun i =>
  if (if i = t then x.place else (s i).place) = .list t then { (if i = t then x else s i) with place := to }
  else if i = t then x else s i

/-- `s` with one reference more to `p`. -/
def more (s : State) (p : Id) : State := fun i => { s i with users := (s i).users + if i = p then 1 else 0 }

/-- `s` with one reference less to `p`. -/
def less (s : State) (p : Id) : State := fun i => { s i with users := (s i).users - if i = p then 1 else 0 }

/-- What the code does, and for the controls two mistakes that it doesn't make. -/
structure Mode where
  /-- `run_one` holds a reference to the nested task while it is in `add_dep` (spec 010 FR54). -/
  holdsNested : Bool := true
  /-- `deactivate_task_core` leaves a dead task to the list or the queue that has it. -/
  leavesTheDead : Bool := true

def code : Mode := {}

/-- After `add_dep(n, t)`, `run_one`'s own reference to the nested task `n` is one like any other. -/
def kept (m : Mode) (s : State) (n : Id) : State := if m.holdsNested then more s n else s

theorem kept_code (s : State) (n : Id) : kept code s n = more s n := rfl

/-- Nobody holds a reference to `t` (`add_dep(n, t)`'s reference to `n` is the place `binds n` of `t`, and that of whoever
makes a task is its place `creating`). -/
def Unheld (m : Mode) (s : State) (t : Id) : Prop :=
  (s t).users = 0 ∧ (s t).self = false ∧ (s t).promised = false ∧ (∀ p, (s t).place ≠ .creating p) ∧
  (∀ c, (s c).holds ≠ some t) ∧ (m.holdsNested = true → ∀ c, (s c).place ≠ .binds t)

inductive Step (m : Mode) : State → State → Prop where
  | spawn (t : Id) (keep : Bool) {s} (h : (s t).place = .none) :
      Step m s (set s t { place := .hand, code := .imp, users := 1, self := keep })
  | spawnOn (t p : Id) (keep : Bool) {s} (h : (s t).place = .none) (hp : 0 < (s p).users) :
      Step m s (set (less s p) t
        { place := .creating p, code := .imp, holds := some p, users := 1, self := keep })
  | pure (t : Id) {s} (h : (s t).place = .none) :
      Step m s (set s t { place := .over, value := true, stores := 1, users := 1 })
  | promiseNew (t : Id) {s} (h : (s t).place = .none) :
      Step m s (set s t { place := .promise, promised := true })
  | dup (t : Id) {s} (h : 0 < (s t).users) : Step m s (more s t)
  | ask (t : Id) {s} (h : (s t).promised = true) : Step m s (more s t)
  | drop (t : Id) {s} (h : 0 < (s t).users) : Step m s (less s t)
  /-- `t1` has no value (asked with its lock held): `t` goes into its list. -/
  | link (t p : Id) {s} (h : (s t).place = .creating p) (hv : (s p).value = false) :
      Step m s (set s t { s t with place := .list p })
  | linkLate (t p : Id) {s} (h : (s t).place = .creating p) (hv : (s p).value = true) :
      Step m s (set s t { s t with place := .hand })
  /-- The same for the rest of a `bind`: the reference to `n` that `run_one` holds is dropped after `add_dep`. -/
  | linkNested (t n : Id) {s} (h : (s t).place = .binds n) (hv : (s n).value = false) :
      Step m s (set (kept m s n) t { kept m s n t with place := .list n })
  | linkNestedLate (t n : Id) {s} (h : (s t).place = .binds n) (hv : (s n).value = true) :
      Step m s (set (kept m s n) t { kept m s n t with place := .hand })
  /-- Whether it lives isn't asked: whoever takes the closure first decides whether it runs, the one that begins it or its death. -/
  | handOn (t : Id) {s} (h : (s t).place = .hand) : Step m s (set s t { s t with place := .ready })
  | run (t : Id) {s} (h : (s t).place = .ready) (hc : (s t).code = .imp) :
      Step m s (set s t { s t with place := .runs, code := .run })
  /-- The same for a `sync` one, before the value is stored that sets it free (spec 010 FR107), and what follows when that's stored. -/
  | begin (t : Id) {s} (h : (s t).place = .hand) (hc : (s t).code = .imp) :
      Step m s (set s t { s t with place := .runs, code := .begins })
  | hasBegun (t : Id) {s} (h : (s t).code = .begins) : Step m s (set s t { s t with code := .run })
  /-- The system refuses the thread that was to run it (spec 010 FR91): it goes to the queue, with its closure, dead by now or not. -/
  | givesBack (t : Id) {s} (h : (s t).code = .run) : Step m s (set s t { s t with place := .hand, code := .imp })
  | neverRuns (t : Id) {s} (h : (s t).place = .hand ∨ (s t).place = .ready) (hc : (s t).code ≠ .imp) (hm : (s t).mark = .dead) :
      Step m s (set s t { s t with place := .over, freed := (s t).freed + 1 })
  | neverRunsAbandoned (t : Id) {s} (h : (s t).place = .hand ∨ (s t).place = .ready) (hm : (s t).mark = .abandoned) :
      Step m s (set s t { s t with place := .over, mark := .unlinked })
  | freeRan (t : Id) {s} (h : (s t).place = .ran) :
      Step m s (set s t { s t with place := .over, freed := (s t).freed + 1 })
  /-- The closure that runs has the reference to `p` now, reads `p`'s value and drops it when it likes. -/
  | consume (t p : Id) {s} (h : (s t).code = .run) (hp : (s t).holds = some p) :
      Step m s (set (more s p) t { more s p t with holds := none })
  | letGo (t : Id) {s} (h : (s t).place = .runs) (hk : (s t).self = true) :
      Step m s (set s t { s t with self := false })
  | finish (t : Id) {s} (h : (s t).place = .runs) (hc : (s t).holds = none) (hm : (s t).mark = .alive)
      (hk : (s t).self = false) :
      Step m s (leave s t
        { s t with place := .over, code := .none, value := true, stores := (s t).stores + 1 } .hand)
  | finishDead (t : Id) {s} (h : (s t).place = .runs) (hc : (s t).holds = none) (hm : (s t).mark ≠ .alive) :
      Step m s (set s t { s t with place := .ran, code := .none })
  /-- `cont`, which holds the nested task `n`, goes into the imp. -/
  | bindOn (t n : Id) {s} (h : (s t).place = .runs) (hc : (s t).holds = none) (hm : (s t).mark = .alive)
      (hn : 0 < (s n).users) :
      Step m s (set (less s n) t { less s n t with place := .binds n, code := .imp, holds := some n })
  | resolvePromise (t : Id) {s} (h : (s t).promised = true) (hv : (s t).value = false) :
      Step m s (leave s t { s t with place := .over, value := true, stores := (s t).stores + 1 } .hand)
  | promiseGone (t : Id) {s} (h : (s t).promised = true) (hv : (s t).value = true) :
      Step m s (set s t { s t with promised := false, users := (s t).users + 1 })
  | dies (t : Id) {s} (hu : Unheld m s t) (h : (s t).place ≠ .none) (hg : (s t).gone = false) :
      Step m s (set s t { s t with gone := true, dying := true })
  | dieDone (t : Id) {s} (h : (s t).dying = true) (hv : (s t).value = true) :
      Step m s (set s t { s t with dying := false, freed := (s t).freed + 1 })
  /-- (It waits while the task is about to begin: that's asked in the step that takes the closure, in `deactivate_task`.) -/
  | dieDead (t : Id) {s} (h : (s t).dying = true) (hv : (s t).value = false) (hm : (s t).mark ≠ .unlinked) (hb : (s t).code ≠ .begins) :
      Step m s (leave s t
        { s t with
          dying := false, mark := .dead
          code := if (s t).code = .imp then .loose else (s t).code
          freed := if m.leavesTheDead then (s t).freed else (s t).freed + 1 } .buried)
  /-- It's queued, and somebody has claimed it before: it has begun by that, so its closure stays, for the thread that comes for it (`Queue::kills`). -/
  | dieClaimed (t : Id) {s} (h : (s t).dying = true) (hv : (s t).value = false) (hp : (s t).place = .ready) (hc : (s t).code = .imp) :
      Step m s (leave s t { s t with dying := false, mark := .dead } .buried)
  | dieUnlinked (t : Id) {s} (h : (s t).dying = true) (hv : (s t).value = false) (hm : (s t).mark = .unlinked) :
      Step m s (leave s t { s t with dying := false, mark := .dead, freed := (s t).freed + 1 } .buried)
  | release (t : Id) {s} (h : (s t).code = .loose) :
      Step m s (set s t { s t with code := .none, holds := none })
  | bury (t : Id) {s} (h : (s t).place = .buried) (hm : (s t).mark ≠ .abandoned) :
      Step m s (set s t { s t with place := .over, freed := (s t).freed + 1 })
  | buryAbandoned (t : Id) {s} (h : (s t).place = .buried) (hm : (s t).mark = .abandoned) :
      Step m s (set s t { s t with place := .over, mark := .unlinked })
  /-- With its own lock held; of a session that's over, which has no task in a queue or at work: this one waits in a list, or
  a thread has just taken it out of one. -/
  | abandon (t : Id) {s} (h : (s t).place = .hand ∨ ∃ p, (s t).place = .list p) (hm : (s t).mark = .alive) :
      Step m s (set s t
        { s t with
          mark := .abandoned
          code := if (s t).code = .imp then .loose else (s t).code
          self := false, users := (s t).users + if (s t).self then 1 else 0 })

inductive Reachable (m : Mode) : State → Prop where
  | init : Reachable m State.init
  | step {s s'} (h : Reachable m s) (st : Step m s s') : Reachable m s'

/-! ## What always holds -/

/-- What holds of one task, by itself. -/
structure Own (x : Task) : Prop where
  empty : x.place = .none → x = {}
  value : x.value = true → x.place = .over ∧ x.mark = .alive
  stores : x.stores = if x.value then 1 else 0
  freed : x.freed ≤ 1
  freed_over : x.freed = 1 → x.place = .over ∧ x.gone = true ∧ x.dying = false
  dying : x.dying = true → x.gone = true ∧ x.mark ≠ .dead ∧ x.freed = 0
  dead : x.mark = .dead → x.gone = true ∧ x.dying = false
  /-- Its last reference has gone and nobody is putting it away: it's freed, or dead and in somebody's hands. -/
  gone : x.gone = true → x.dying = false → x.freed = 0 → x.mark = .dead ∧ x.place ≠ .over
  over : x.place = .over → x.value = false → x.freed = 0 → x.mark = .unlinked
  unlinked : x.mark = .unlinked → x.place = .over ∧ x.value = false ∧ x.freed = 0
  abandoned : x.mark = .abandoned → x.place = .hand ∨ x.place = .ready ∨ x.place = .buried ∨ ∃ p, x.place = .list p
  unheld : x.gone = true → x.users = 0 ∧ x.self = false ∧ x.promised = false ∧ ∀ p, x.place ≠ .creating p
  imp : x.code = .imp → (x.mark = .alive ∨ x.mark = .dead ∧ (x.place = .hand ∨ x.place = .ready)) ∧
    (x.place = .hand ∨ x.place = .ready ∨ (∃ p, x.place = .creating p) ∨ (∃ p, x.place = .binds p) ∨ ∃ p, x.place = .list p)
  run : x.code = .run ∨ x.code = .begins → x.place = .runs
  hand : x.place = .hand → x.mark = .alive → x.code = .imp
  ready : x.place = .ready → x.mark = .alive → x.code = .imp
  runs : x.place = .runs → x.code = .run ∨ x.code = .begins
  ran : x.place = .ran → x.mark = .dead
  holds : x.holds ≠ none → x.code ≠ .none
  creating : ∀ p, x.place = .creating p → x.holds = some p ∧ x.code = .imp
  binds : ∀ p, x.place = .binds p → x.mark = .alive → x.holds = some p ∧ x.code = .imp
  binds_dead : ∀ p, x.place = .binds p → x.mark ≠ .alive → x.mark = .dead
  list : ∀ p, x.place = .list p → x.mark = .alive → x.holds = some p ∧ x.code = .imp
  promise : x.place = .promise → x.promised = true
  promised : x.promised = true → x.mark = .alive ∧ x.code = .none ∧ (x.place = .promise ∨ x.value = true)
  buried : x.place = .buried → x.mark = .dead ∨ x.mark = .abandoned

/-- What holds of a task and one that it has to do with. -/
structure Inv (s : State) : Prop where
  own : ∀ t, Own (s t)
  /-- A closure holds a task whose last reference hasn't gone. -/
  holds : ∀ c p, (s c).holds = some p → (s p).gone = false ∧ (s p).place ≠ .none
  binds : ∀ c p, (s c).place = .binds p → (s p).gone = false ∧ (s p).place ≠ .none
  /-- A list is that of a task that's there, unfinished and not dead. -/
  list : ∀ c p, (s c).place = .list p → (s p).value = false ∧ (s p).mark ≠ .dead ∧ (s p).freed = 0 ∧ (s p).place ≠ .none
  /-- What can run waits for nothing any more. -/
  waited : ∀ c p, (s c).holds = some p → (s c).code = .imp ∨ (s c).code = .run ∨ (s c).code = .begins →
    (s c).place = .hand ∨ (s c).place = .ready ∨ (s c).place = .runs → (s p).value = true

theorem inv_init : Inv State.init := by
  constructor
  case own => intro t; constructor <;> simp [State.init]
  all_goals simp [State.init]

/-- Each of the things that `Own` says of a task after a step, from all that it says of the task before. -/
local macro "each_of " o:ident " by " t:tacticSeq : tactic =>
  `(tactic| (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := $o
             constructor <;> first | assumption | ($t)))

/-- One of a live task's references more or less. -/
theorem Own.users {x : Task} (o : Own x) (hg : x.gone = false) (hp : x.place ≠ .none) (n : Nat) :
    Own { x with users := n } := by
  each_of o by simp_all

/-- Out of the list of a task that ended. -/
theorem Own.toHand {x : Task} (o : Own x) {p : Id} (h : x.place = .list p) : Own { x with place := .hand } := by
  each_of o by simp_all

/-- Out of the list of a task that died. -/
theorem Own.toBuried {x : Task} (o : Own x) {p : Id} (h : x.place = .list p) (hm : x.mark ≠ .alive) :
    Own { x with place := .buried } := by
  cases hk : x.mark <;> each_of o by simp_all

theorem own_set {s : State} (own : ∀ i, Own (s i)) {t : Id} {x : Task} (hx : Own x) (i : Id) : Own (set s t x i) := by
  unfold set; split
  · exact hx
  · exact own i

theorem own_leave {s : State} (own : ∀ i, Own (s i)) {t : Id} {x : Task} {to : Place} (hx : Own x)
    (hx' : x.place = .list t → Own { x with place := to })
    (hc : ∀ c, (s c).place = .list t → Own { s c with place := to }) (i : Id) : Own (leave s t x to i) := by
  unfold leave
  by_cases hi : i = t
  · by_cases hp : x.place = .list t <;> simp [hi, hp, hx]
    exact hx' hp
  · by_cases hp : (s i).place = .list t <;> simp [hi, hp, own i]
    exact hc i hp

theorem own_more {s : State} (own : ∀ i, Own (s i)) {p : Id} (hg : (s p).gone = false) (hp : (s p).place ≠ .none) (i : Id) :
    Own (more s p i) := by
  unfold more
  by_cases h : i = p
  · subst h; exact (own i).users hg hp _
  · simpa [h] using own i

theorem live {x : Task} (o : Own x) (hu : 0 < x.users) : x.gone = false ∧ x.place ≠ .none := by
  constructor
  · cases h : x.gone with
    | false => rfl
    | true => have := (o.unheld h).1; omega
  · intro h; have := o.empty h; rw [this] at hu; exact absurd hu (by decide)

theorem own_less {s : State} (own : ∀ i, Own (s i)) {p : Id} (hu : 0 < (s p).users) (i : Id) : Own (less s p i) := by
  have ⟨hg, hp⟩ := live (own p) hu
  unfold less
  by_cases h : i = p
  · subst h; exact (own i).users hg hp _
  · simpa [h] using own i

/-! ### Every task by itself: what each step does to the one it's about -/

theorem Own.by_link {x : Task} (o : Own x) {p : Id} (h : x.place = .creating p) :
    Own { x with place := .list p } := by
  each_of o by simp_all

theorem Own.by_linkLate {x : Task} (o : Own x) {p : Id} (h : x.place = .creating p) :
    Own { x with place := .hand } := by
  each_of o by simp_all

theorem Own.by_linkNested {x : Task} (o : Own x) {n : Id} (h : x.place = .binds n) :
    Own { x with place := .list n } := by
  each_of o by simp_all

theorem Own.by_linkNestedLate {x : Task} (o : Own x) {n : Id} (h : x.place = .binds n) :
    Own { x with place := .hand } := by
  each_of o by simp_all

theorem Own.by_handOn {x : Task} (o : Own x) (h : x.place = .hand) : Own { x with place := .ready } := by
  each_of o by grind

theorem Own.by_run {x : Task} (o : Own x) (h : x.place = .ready) (hc : x.code = .imp) :
    Own { x with place := .runs, code := .run } := by
  cases hk : x.mark <;> each_of o by simp_all

theorem Own.by_begin {x : Task} (o : Own x) (h : x.place = .hand) (hc : x.code = .imp) :
    Own { x with place := .runs, code := .begins } := by
  cases hk : x.mark <;> each_of o by simp_all

theorem Own.by_hasBegun {x : Task} (o : Own x) (h : x.code = .begins) : Own { x with code := .run } := by
  each_of o by simp_all

theorem Own.by_givesBack {x : Task} (o : Own x) (h : x.code = .run) : Own { x with place := .hand, code := .imp } := by
  cases hk : x.mark <;> each_of o by grind

theorem Own.by_neverRuns {x : Task} (o : Own x) (h : x.place = .hand ∨ x.place = .ready) (hc : x.code ≠ .imp) (hm : x.mark = .dead) :
    Own { x with place := .over, freed := x.freed + 1 } := by
  each_of o by grind

theorem Own.by_neverRunsAbandoned {x : Task} (o : Own x) (h : x.place = .hand ∨ x.place = .ready) (hm : x.mark = .abandoned) :
    Own { x with place := .over, mark := .unlinked } := by
  each_of o by grind

theorem Own.by_freeRan {x : Task} (o : Own x) (h : x.place = .ran) :
    Own { x with place := .over, freed := x.freed + 1 } := by
  each_of o by grind

theorem Own.by_consume {x : Task} (o : Own x) (h : x.code = .run) :
    Own { x with holds := none } := by
  each_of o by simp_all

theorem Own.by_letGo {x : Task} (o : Own x) (h : x.place = .runs) :
    Own { x with self := false } := by
  each_of o by simp_all

theorem Own.by_finish {x : Task} (o : Own x) (h : x.place = .runs) (hc : x.holds = none) (hm : x.mark = .alive) :
    Own { x with place := .over, code := .none, value := true, stores := x.stores + 1 } := by
  each_of o by simp_all

theorem Own.by_finishDead {x : Task} (o : Own x) (h : x.place = .runs) (hc : x.holds = none) (hm : x.mark ≠ .alive) :
    Own { x with place := .ran, code := .none } := by
  cases hk : x.mark <;> each_of o by grind

theorem Own.by_bindOn {x : Task} (o : Own x) (h : x.place = .runs) (hm : x.mark = .alive) (n : Id) :
    Own { x with place := .binds n, code := .imp, holds := some n } := by
  each_of o by simp_all

theorem Own.by_resolvePromise {x : Task} (o : Own x) (h : x.promised = true) (hv : x.value = false) :
    Own { x with place := .over, value := true, stores := x.stores + 1 } := by
  each_of o by simp_all

theorem Own.by_promiseGone {x : Task} (o : Own x) (h : x.promised = true) (hv : x.value = true) :
    Own { x with promised := false, users := x.users + 1 } := by
  each_of o by simp_all

theorem Own.by_dies {x : Task} (o : Own x) (h : x.place ≠ .none) (hg : x.gone = false) (h1 : x.users = 0)
    (h2 : x.self = false) (h3 : x.promised = false) (h4 : ∀ p, x.place ≠ .creating p) :
    Own { x with gone := true, dying := true } := by
  each_of o by grind

theorem Own.by_dieDone {x : Task} (o : Own x) (h : x.dying = true) (hv : x.value = true) :
    Own { x with dying := false, freed := x.freed + 1 } := by
  each_of o by simp_all

theorem Own.by_dieDead {x : Task} (o : Own x) (h : x.dying = true) (hv : x.value = false) (hm : x.mark ≠ .unlinked) :
    Own { x with dying := false, mark := .dead, code := if x.code = .imp then .loose else x.code } := by
  each_of o by grind

theorem Own.by_dieClaimed {x : Task} (o : Own x) (h : x.dying = true) (hv : x.value = false) (hp : x.place = .ready) :
    Own { x with dying := false, mark := .dead } := by
  each_of o by grind

theorem Own.by_dieUnlinked {x : Task} (o : Own x) (h : x.dying = true) (hm : x.mark = .unlinked) :
    Own { x with dying := false, mark := .dead, freed := x.freed + 1 } := by
  each_of o by simp_all

theorem Own.by_release {x : Task} (o : Own x) (h : x.code = .loose) :
    Own { x with code := .none, holds := none } := by
  each_of o by simp_all

theorem Own.by_bury {x : Task} (o : Own x) (h : x.place = .buried) (hm : x.mark ≠ .abandoned) :
    Own { x with place := .over, freed := x.freed + 1 } := by
  each_of o by grind

theorem Own.by_buryAbandoned {x : Task} (o : Own x) (h : x.place = .buried) (hm : x.mark = .abandoned) :
    Own { x with place := .over, mark := .unlinked } := by
  each_of o by grind

theorem Own.by_abandon {x : Task} (o : Own x) (h : x.place = .hand ∨ ∃ p, x.place = .list p) (hm : x.mark = .alive) :
    Own { x with
      mark := .abandoned, code := if x.code = .imp then .loose else x.code
      self := false, users := x.users + if x.self then 1 else 0 } := by
  each_of o by grind

/-- Whoever dies with the task that it waits for is dead or was abandoned: a live one's closure holds that task. -/
theorem list_of_the_dying {s : State} (I : Inv s) {c t : Id} (h : (s c).place = .list t) (hd : (s t).dying = true) :
    (s c).mark ≠ .alive := by
  intro hm
  have h1 := ((I.own c).list t h hm).1
  have h2 := (I.holds c t h1).1
  rw [((I.own t).dying hd).1] at h2; exact absurd h2 (by decide)

theorem own_step {s s' : State} (I : Inv s) (st : Step code s s') : ∀ i, Own (s' i) := by
  have own := I.own
  cases st with
  | spawn t keep h => exact own_set own (by constructor <;> simp)
  | spawnOn t p keep h hp => exact own_set (own_less own hp) (by constructor <;> simp)
  | pure t h => exact own_set own (by constructor <;> simp)
  | promiseNew t h => exact own_set own (by constructor <;> simp)
  | dup t h => exact own_more own (live (own t) h).1 (live (own t) h).2
  | ask t h =>
    refine own_more own ?_ ?_
    · cases hg : (s t).gone with
      | false => rfl
      | true => rw [((own t).unheld hg).2.2.1] at h; exact absurd h (by decide)
    · intro hp; rw [(own t).empty hp] at h; exact absurd h (by decide)
  | drop t h => exact own_less own h
  | link t p h hv => exact own_set own ((own t).by_link h)
  | linkLate t p h hv => exact own_set own ((own t).by_linkLate h)
  | linkNested t n h hv =>
    have own' := own_more own (I.binds t n h).1 (I.binds t n h).2
    exact own_set own' ((own' t).by_linkNested h)
  | linkNestedLate t n h hv =>
    have own' := own_more own (I.binds t n h).1 (I.binds t n h).2
    exact own_set own' ((own' t).by_linkNestedLate h)
  | handOn t h => exact own_set own ((own t).by_handOn h)
  | run t h hc => exact own_set own ((own t).by_run h hc)
  | begin t h hc => exact own_set own ((own t).by_begin h hc)
  | hasBegun t h => exact own_set own ((own t).by_hasBegun h)
  | givesBack t h => exact own_set own ((own t).by_givesBack h)
  | neverRuns t h hc hm => exact own_set own ((own t).by_neverRuns h hc hm)
  | neverRunsAbandoned t h hm => exact own_set own ((own t).by_neverRunsAbandoned h hm)
  | freeRan t h => exact own_set own ((own t).by_freeRan h)
  | consume t p h hp =>
    have own' := own_more own (I.holds t p hp).1 (I.holds t p hp).2
    exact own_set own' ((own' t).by_consume h)
  | letGo t h hk => exact own_set own ((own t).by_letGo h)
  | finish t h hc hm hk => exact own_leave own ((own t).by_finish h hc hm) (by simp) fun c hc => (own c).toHand hc
  | finishDead t h hc hm => exact own_set own ((own t).by_finishDead h hc hm)
  | bindOn t n h hc hm hn =>
    have own' := own_less own hn
    exact own_set own' ((own' t).by_bindOn h hm n)
  | resolvePromise t h hv => exact own_leave own ((own t).by_resolvePromise h hv) (by simp) fun c hc => (own c).toHand hc
  | promiseGone t h hv => exact own_set own ((own t).by_promiseGone h hv)
  | dies t hu h hg => exact own_set own ((own t).by_dies h hg hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1)
  | dieDone t h hv => exact own_set own ((own t).by_dieDone h hv)
  | dieDead t h hv hm =>
    exact own_leave own ((own t).by_dieDead h hv hm) (fun hp => ((own t).by_dieDead h hv hm).toBuried hp (by simp))
      fun c hc => (own c).toBuried hc (list_of_the_dying I hc h)
  | dieClaimed t h hv hp hc =>
    exact own_leave own ((own t).by_dieClaimed h hv hp) (fun hl => ((own t).by_dieClaimed h hv hp).toBuried hl (by simp))
      fun c hc => (own c).toBuried hc (list_of_the_dying I hc h)
  | dieUnlinked t h hv hm =>
    exact own_leave own ((own t).by_dieUnlinked h hm) (fun hp => ((own t).by_dieUnlinked h hm).toBuried hp (by simp))
      fun c hc => (own c).toBuried hc (list_of_the_dying I hc h)
  | release t h => exact own_set own ((own t).by_release h)
  | bury t h hm => exact own_set own ((own t).by_bury h hm)
  | buryAbandoned t h hm => exact own_set own ((own t).by_buryAbandoned h hm)
  | abandon t h hm => exact own_set own ((own t).by_abandon h hm)

/-! ### Two tasks that have to do with each other -/

theorem holds_step {s s' : State} (I : Inv s) (st : Step code s s') :
    ∀ c p, (s' c).holds = some p → (s' p).gone = false ∧ (s' p).place ≠ .none := by
  have ⟨own, holds, binds, list, waited⟩ := I
  have alive : ∀ q, 0 < (s q).users → (s q).gone = false ∧ (s q).place ≠ .none := fun q h => live (own q) h
  cases st <;> intro c p hcp <;> have h1 := holds c p <;> have h2 := own p <;> (try simp only [kept_code] at *) <;>
    simp only [set, leave, less, more, code, Unheld] at * <;> grind

theorem binds_step {s s' : State} (I : Inv s) (st : Step code s s') :
    ∀ c p, (s' c).place = .binds p → (s' p).gone = false ∧ (s' p).place ≠ .none := by
  have ⟨own, holds, binds, list, waited⟩ := I
  have alive : ∀ q, 0 < (s q).users → (s q).gone = false ∧ (s q).place ≠ .none := fun q h => live (own q) h
  cases st <;> intro c p hcp <;> have h1 := binds c p <;> have h2 := own p <;> (try simp only [kept_code] at *) <;>
    simp only [set, leave, less, more, code, Unheld] at * <;> grind

theorem list_step {s s' : State} (I : Inv s) (st : Step code s s') : ∀ c p, (s' c).place = .list p →
      (s' p).value = false ∧ (s' p).mark ≠ .dead ∧ (s' p).freed = 0 ∧ (s' p).place ≠ .none := by
  have ⟨own, holds, binds, list, waited⟩ := I
  have alive : ∀ q, 0 < (s q).users → (s q).gone = false ∧ (s q).place ≠ .none := fun q h => live (own q) h
  -- a task whose last reference hasn't gone isn't dead, nor freed
  have there : ∀ q, (s q).gone = false → (s q).mark ≠ .dead ∧ (s q).freed = 0 := fun q h => by
    have h1 := (own q).dead; have h2 := (own q).freed; have h3 := (own q).freed_over
    constructor
    · intro hd; rw [(h1 hd).1] at h; exact absurd h (by decide)
    · have : (s q).freed ≠ 1 := fun hf => by rw [(h3 hf).2.1] at h; exact absurd h (by decide)
      omega
  intro c p hcp
  have h1 := list c p
  have h2 := own p
  cases st with
  | link t q h hv =>
    have h4 := holds t q ((own t).creating q h).1
    have h5 := there q h4.1
    simp only [set] at *; grind
  | linkNested t n h hv =>
    have h4 := binds t n h
    have h5 := there n h4.1
    simp only [kept_code] at *; simp only [set, more] at *; grind
  | neverRuns t h hc hm =>
    have h6 := list c t
    simp only [set] at *; grind
  | freeRan t h =>
    have h5 := (own t).ran h
    have h6 := list c t
    simp only [set] at *; grind
  | dieDead t h hv hm => simp only [leave, code] at *; grind
  | dieUnlinked t h hv hm =>
    have h4 := (own t).unlinked hm
    simp only [leave] at *; grind
  | bury t h hm =>
    have h5 : (s t).mark = .dead := by have := (own t).buried h; simp_all
    have h6 := list c t
    simp only [set] at *; grind
  | _ =>
    have h3 := own c
    (try simp only [kept_code] at *); simp only [set, leave, less, more, code, Unheld] at *; grind

theorem waited_step {s s' : State} (I : Inv s) (st : Step code s s') : ∀ c p, (s' c).holds = some p →
      (s' c).code = .imp ∨ (s' c).code = .run ∨ (s' c).code = .begins →
      (s' c).place = .hand ∨ (s' c).place = .ready ∨ (s' c).place = .runs → (s' p).value = true := by
  have ⟨own, holds, binds, list, waited⟩ := I
  intro c p hcp hi hr
  have h1 := waited c p
  cases st with
  | linkLate t q h hv =>
    have h4 := (own t).creating q h
    simp only [set] at *; grind
  | linkNestedLate t n h hv =>
    have h4 := (own t).binds n h
    have h5 := (own t).imp
    have h6 := (own t).run
    simp only [kept_code] at *; simp only [set, more] at *; grind
  | run t h hc =>
    simp only [set] at *; grind
  | begin t h hc =>
    simp only [set] at *; grind
  | givesBack t h =>
    have h4 := (own t).run (.inl h)
    simp only [set] at *; grind
  | finish t h hc hm hk =>
    have h4 := (own c).list t
    have h5 := (own c).imp
    have h6 := (own c).run
    simp only [leave] at *; grind
  | resolvePromise t h hv =>
    have h4 := (own c).list t
    have h5 := (own c).imp
    have h6 := (own c).run
    simp only [leave] at *; grind
  | _ =>
    have h2 := own p
    have h3 := own c
    (try simp only [kept_code] at *); simp only [set, leave, less, more, code, Unheld] at *; grind

/-- One step of the code's keeps all of it. -/
theorem inv_step {s s' : State} (I : Inv s) (st : Step code s s') : Inv s' :=
  ⟨own_step I st, holds_step I st, binds_step I st, list_step I st, waited_step I st⟩

theorem inv_reachable {s : State} (h : Reachable code s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ st I => exact inv_step I st

/-! ## What it's for -/

/-- Nobody has `t` any more: no list, queue or thread, no reference, and nobody who is about to use one. -/
def Nobodys (s : State) (t : Id) : Prop :=
  (s t).place = .over ∧ (s t).dying = false ∧ Unheld code s t ∧
  ∀ c, (s c).place ≠ .list t ∧ (s c).place ≠ .creating t ∧ (s c).place ≠ .binds t

/-- **Theorem 1.** For every order of every thread's steps: a task is freed once at most, and once it is, it's nobody's.
So no thread reads or writes a freed task: each that does has it by its place, its reference or its last reference's end. -/
theorem no_use_after_free {s : State} (h : Reachable code s) (t : Id) :
    (s t).freed ≤ 1 ∧ ((s t).freed = 1 → Nobodys s t) := by
  have I := inv_reachable h
  have o := I.own t
  refine ⟨o.freed, fun hf => ?_⟩
  have ⟨h1, h2, h3⟩ := o.freed_over hf
  have ⟨h4, h5, h6, h7⟩ := o.unheld h2
  have no : ∀ {b : Bool}, b = true → b = false → False := by intro b x y; rw [x] at y; exact absurd y (by decide)
  have h8 : ∀ c, (s c).holds ≠ some t := fun c hc => no h2 (I.holds c t hc).1
  have h9 : ∀ c, (s c).place ≠ .binds t := fun c hc => no h2 (I.binds c t hc).1
  refine ⟨h1, h3, ⟨h4, h5, h6, h7, h8, fun _ => h9⟩, fun c => ⟨fun hc => ?_, fun hc => ?_, h9 c⟩⟩
  · have := (I.list c t hc).2.2.1; omega
  · exact h8 c ((I.own c).creating t hc).1

/-- **Theorem 2.** A task that isn't freed is somebody's: it has a reference, a thread is putting it away, or it is in a
list, a queue or a thread's hands, where it's freed. -/
theorem no_task_is_lost {s : State} (h : Reachable code s) (t : Id) (hf : (s t).freed = 0) :
    (s t).gone = false ∨ (s t).dying = true ∨ (s t).place ≠ .over := by
  have o := (inv_reachable h).own t
  cases hg : (s t).gone with
  | false => exact .inl rfl
  | true =>
    cases hd : (s t).dying with
    | true => exact .inr (.inl rfl)
    | false => exact .inr (.inr (o.gone hg hd hf).2)

/-- **Theorem 3.** A value is stored once at most, and never into a task that somebody still runs or has in a list. -/
theorem one_value {s : State} (h : Reachable code s) (t : Id) :
    (s t).stores ≤ 1 ∧ ((s t).value = true → (s t).place = .over) := by
  have o := (inv_reachable h).own t
  refine ⟨?_, fun hv => (o.value hv).1⟩
  have := o.stores; split at this <;> omega

/-- **Theorem 4.** What waited for a task runs once that one has its value, which is still there. -/
theorem runs_after_what_it_waits_for {s : State} (h : Reachable code s) {c p : Id} (hr : (s c).place = .runs)
    (hp : (s c).holds = some p) : (s p).value = true ∧ (s p).freed = 0 := by
  have I := inv_reachable h
  refine ⟨I.waited c p hp (.inr ((I.own c).runs hr)) (.inr (.inr hr)), ?_⟩
  have hg := (I.holds c p hp).1
  have := (I.own p).freed
  have : (s p).freed ≠ 1 := fun hf => by rw [((I.own p).freed_over hf).2.1] at hg; exact absurd hg (by decide)
  omega

/-- **Theorem 5.** `deactivate_task_core` frees the dependents of a dying task without asking whether they are dead: they are,
or were abandoned, which it asks. -/
theorem who_dies_with_the_task_it_waits_for {s : State} (h : Reachable code s) {c t : Id} (hc : (s c).place = .list t)
    (hd : (s t).dying = true) : (s c).mark = .dead ∨ (s c).mark = .abandoned := by
  have I := inv_reachable h
  have h1 := list_of_the_dying I hc hd
  have h2 := (I.own c).unlinked
  cases hk : (s c).mark <;> simp_all

/-! ## Controls: two mistakes, and what they lead to -/

/-- Without `run_one`'s own reference to the nested task (spec 010 FR54): the task that runs, 0, puts its continuation into
its imp and gives its lock back. Its last reference goes, with it the continuation and the nested task 1, which is freed.
And then `add_dep(1, 0)` reads it. -/
theorem bug_the_nested_task_isn't_held :
    ∃ s, Reachable { holdsNested := false } s ∧ (s 1).freed = 1 ∧ (s 0).place = .binds 1 := by
  have h := Reachable.init (m := { holdsNested := false })
  have h := h.step (.spawn 0 false rfl)
  have h := h.step (.handOn 0 rfl)
  have h := h.step (.run 0 rfl rfl)
  have h := h.step (.spawn 1 false rfl)
  have h := h.step (.bindOn 0 1 rfl rfl rfl (by decide))
  have h := h.step (.drop 0 (by decide))
  have h := h.step (.dies 0
    ⟨rfl, rfl, rfl, nofun, fun c => by by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> simp [set, less, State.init, h0, h1], nofun⟩
    nofun rfl)
  have h := h.step (.dieDead 0 rfl rfl nofun nofun)
  have h := h.step (.release 0 rfl)
  have h := h.step (.dies 1
    ⟨rfl, rfl, rfl, nofun,
      fun c => by by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> simp [set, leave, less, State.init, h0, h1], nofun⟩
    nofun rfl)
  have h := h.step (.dieDead 1 rfl rfl nofun nofun)
  have h := h.step (.neverRuns 1 (.inl rfl) nofun rfl)
  exact ⟨_, h, rfl, rfl⟩

/-- A dead task that `deactivate_task_core` frees at once, though a thread is about to hand it on: it's freed twice. -/
theorem bug_a_dead_task_is_freed_at_once :
    ∃ s, Reachable { leavesTheDead := false } s ∧ (s 0).freed = 2 := by
  have h := Reachable.init (m := { leavesTheDead := false })
  have h := h.step (.spawn 0 false rfl)
  have h := h.step (.drop 0 (by decide))
  have h := h.step (.dies 0
    ⟨rfl, rfl, rfl, nofun, fun c => by by_cases h0 : c = 0 <;> simp [set, less, State.init, h0],
      fun _ c => by by_cases h0 : c = 0 <;> simp [set, less, State.init, h0]⟩
    nofun rfl)
  have h := h.step (.dieDead 0 rfl rfl nofun nofun)
  have h := h.step (.neverRuns 0 (.inl rfl) nofun rfl)
  exact ⟨_, h, rfl⟩

#print axioms no_use_after_free
#print axioms no_task_is_lost
#print axioms one_value
#print axioms runs_after_what_it_waits_for
#print axioms who_dies_with_the_task_it_waits_for
#print axioms bug_the_nested_task_isn't_held
#print axioms bug_a_dead_task_is_freed_at_once

end TaskOwnership

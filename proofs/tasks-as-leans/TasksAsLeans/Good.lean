import TasksAsLeans.Whole

/-!
# What holds in every state of slean's manager

A task that waits, is queued or runs is in one place: `loc` says in which. `GoodAt` says that, and what else the steps need. In the middle of a hold some
tasks are in no list yet (`lim`). `Search/Places.lean` asks the same of all states of small programs.
-/

/-- A task that runs, or a list that's left: all that can stand below the top of a thread. -/
def Tasks.LFr.calm {L : Type} : LFr L → Bool
  | .runs _ _ | .hands _ => true
  | _ => false

namespace Tasks.LSt
variable {M L V : Type}

/-- The tasks that a thread runs or is about to let wait, and those that are left to it. -/
def running : List (LFr L) → List Tid
  | [] => []
  | .runs (some t) _ :: fs | .looked t _ _ :: fs | .adds t _ :: fs | .starts t :: fs => t :: running fs
  | _ :: fs => running fs
def leftOver : List (LFr L) → List Tid
  | [] => []
  | .hands r :: fs => r ++ leftOver fs
  | _ :: fs => leftOver fs

inductive Place where
  | queue (p : Nat) | line | dep (t : Tid) | left (i : Thr) | runs (i : Thr)
  /-- Taken out of the line or the queue, and not yet anywhere else. -/
  | limbo
deriving DecidableEq

/-- The tasks at that place, in order. -/
def at_ (s : LSt M L V) (lim : List Tid) : Place → List Tid
  | .queue p => s.queue p
  | .line => s.line.flatMap (·.free)
  | .dep t => s.depsOf t
  | .left i => (s.threads i).elim [] fun h => leftOver h.frames
  | .runs i => (s.threads i).elim [] fun h => running h.frames
  | .limbo => lim

/-! What follows goes by the table of tasks `T` alone, so that a change of the queue, the line or the counts can't touch it. -/

abbrev Table (L V : Type) := Tid → Option (Task L V)
def Table.has (T : Table L V) (t : Tid) : Bool := (T t).any (·.val.isSome)
def Table.pool (T : Table L V) (c : Option Tid) : Bool := match (c.bind fun t => (T t).map fun x => x.kind : Option Kind) with
  | some (.queued _) => true
  | _ => false

/-- Its code can begin, if it's alive: what it takes its value from has one, or it takes none. -/
def CanBegin (T : Table L V) (x : Task L V) : Prop := x.dead = true ∨ ∃ f c, x.code = some (f, c) ∧ ∀ u, f = some u → T.has u = true

/-- What a task is like, by where it is. -/
def InPlace (T : Table L V) (x : Task L V) : Place → Prop
  | .queue p => x.kind = .queued p ∧ CanBegin T x
  | .line => (x.dead = true ∨ x.kind ≠ .sync) ∧ CanBegin T x
  | .dep u => x.dead = true ∨ ∃ c, x.code = some (some u, c)
  | .left _ | .limbo => CanBegin T x
  | .runs _ => True

/-- What's below in a thread: a task that isn't `sync` is the lowest, and has the thread of its own number; the main thread is 0. -/
def Stack (T : Table L V) (i : Thr) : List (LFr L) → Prop
  | [] => True
  | .runs none _ :: fs => fs = [] ∧ i = 0
  | .runs (some t) _ :: fs | .looked t _ _ :: fs | .adds t _ :: fs => (((T t).any (·.kind == .sync) = true ∧ fs ≠ []) ∨ (fs = [] ∧ i = t + 1)) ∧ Stack T i fs
  | .starts t :: fs => fs = [] ∧ i = t + 1
  | .hands _ :: fs => Stack T i fs

/-- Who runs has begun: only one that's about to wait again has code, and one whose thread hasn't got to it yet. -/
def Begun (T : Table L V) : List (LFr L) → Prop
  | .adds t t1 :: fs => (∃ x, T t = some x ∧ (x.dead = true ∨ ∃ c, x.code = some (some t1, c))) ∧ ∀ u ∈ running fs, ∃ x, T u = some x ∧ x.code = none
  | .starts t :: fs => (∃ x, T t = some x ∧ CanBegin T x) ∧ ∀ u ∈ running fs, ∃ x, T u = some x ∧ x.code = none
  | fs => ∀ u ∈ running fs, ∃ x, T u = some x ∧ x.code = none

def WaitsOk (P : Prog M L V) (T : Table L V) (h : LTh L) : Prop := match h.waits with
  | none => h.lends = false ∧ h.told = false ∧ h.asked = false
  | some ts => ∃ c l fs, h.frames = .runs c l :: fs ∧ (h.told = true → ts.any T.has = true) ∧
      ((∃ t k, P.act l = .wait t k ∧ ts = [t] ∧ (h.lends = true → T.pool c = true ∧ h.asked = false) ∧ (h.lends = false → T.pool c = true → h.told = true)) ∨
        ((∃ k, P.act l = .waitAny ts k) ∧ h.lends = false))

structure ThreadOk (P : Prog M L V) (T : Table L V) (i : Thr) (h : LTh L) : Prop where
  more : h.frames ≠ []
  stack : Stack T i h.frames
  calm : ∀ f ∈ h.frames.tail, f.calm = true
  begun : Begun T h.frames
  /-- A worker's thread is that of a task of the queue's, and the other way round. -/
  worker : h.worker = (i != 0 && T.pool (some (i - 1)))
  waits : WaitsOk P T h
  /-- The task whose thread it is isn't a `sync` one. -/
  plain : i ≠ 0 → (T (i - 1)).any (·.kind == .sync) = false

structure GoodAt (P : Prog M L V) (s : LSt M L V) (lim : List Tid) (loc : Tid → Option Place) : Prop where
  mem : ∀ pl t, t ∈ s.at_ lim pl ↔ loc t = some pl
  nodup : ∀ pl, (s.at_ lim pl).Nodup
  task : ∀ t pl, loc t = some pl → ∃ x, s.tasks t = some x ∧ x.val = none ∧ x.promise = false ∧ InPlace s.tasks x pl
  /-- One that's in a place has no thread, unless it runs there. (Once it has ended its thread may still run `sync` ones.) -/
  own : ∀ t pl, loc t = some pl → pl ≠ .runs (t + 1) → s.threads (t + 1) = none
  /-- Nobody waits for one that has a value. -/
  over : ∀ t x, s.tasks t = some x → x.val.isSome → x.deps = [] ∧ x.code = none
  promise : ∀ t x, s.tasks t = some x → x.promise = true → x.code = none
  dead : ∀ t x, s.tasks t = some x → x.dead = true → x.code = none
  /-- One that's in no place has nothing to run. -/
  nowhere : ∀ t x, s.tasks t = some x → loc t = none → x.code = none
  there : ∀ t, (s.tasks t).isSome ↔ t < s.nextTask
  threads : ∀ i, s.nextTask < i → s.threads i = none
  thread : ∀ i h, s.threads i = some h → ThreadOk P s.tasks i h
  /-- Official Lean has made at least as many workers as have a task here. -/
  made : s.withTask ≤ s.made

/-- What holds between two holds. -/
def Good (P : Prog M L V) (s : LSt M L V) : Prop := ∃ loc, s.GoodAt P [] loc

end Tasks.LSt

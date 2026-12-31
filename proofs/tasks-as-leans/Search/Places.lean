import TasksAsLeans.Good
import Search.Small

/-!
# Each task is in one place (as a test: `Good.lean` has the invariant that's proved)

A task without a value is in the queue, in the line, waits for another one, is left to be handed on by a thread, or runs on one. `fine` asks that of a
state of a small program, and what else the proofs need.
-/

namespace Tasks.Small

inductive Place where
  | queue | line | dep (t : Tid) | left (i : Thr) | runs (i : Thr)
deriving BEq, Repr

def placesOf (i : Thr) : List (LFr L) → List (Tid × Place)
  | [] => []
  | .runs (some t) _ :: fs | .looked t _ _ :: fs | .adds t _ :: fs | .starts t :: fs => (t, .runs i) :: placesOf i fs
  | .hands r :: fs => r.map (·, .left i) ++ placesOf i fs
  | _ :: fs => placesOf i fs

def places (s : LSt Mem L Unit) : List (Tid × Place) :=
  (List.range 9).flatMap (fun p => (s.queue p).map (·, .queue)) ++ s.line.flatMap (fun e => e.free.map (·, .line)) ++
  (List.range s.nextTask).flatMap (fun t => ((s.tasks t).elim [] (·.deps)).map (·, .dep t)) ++
  (List.range (s.nextTask + 1)).flatMap fun i => (s.threads i).elim [] fun h => placesOf i h.frames

/-- What's below a task that isn't `sync`: nothing, and its thread is its own. -/
def framesFine (s : LSt Mem L Unit) (i : Thr) : List (LFr L) → Bool
  | [] => true
  | .runs none _ :: fs => fs.isEmpty && i == 0
  | .runs (some t) _ :: fs | .looked t _ _ :: fs | .adds t _ :: fs => (((s.tasks t).any (·.kind == .sync) && !fs.isEmpty) || (fs.isEmpty && i == t + 1)) && framesFine s i fs
  | .hands _ :: fs => framesFine s i fs
  | .starts t :: fs => fs.isEmpty && i == t + 1 && (s.tasks t).any (·.kind == .dedicated)

/-- Which of these doesn't hold. -/
def fine (s : LSt Mem L Unit) : List String :=
  let pl := places s
  let task (t : Tid) (p : Task L Unit → Bool) := (s.tasks t).any p
  let ended (x : Task L Unit) := x.dead || x.code.any fun c => c.1.all s.has
  let bad (n : String) (b : Bool) := if b then [] else [n]
  bad "once" (pl.map (·.1)).Nodup ++
  bad "no value" (pl.all fun (t, _) => task t (·.val.isNone)) ++
  bad "its thread" (pl.all fun (t, p) => match p with | .runs _ => true | _ => (s.threads (t + 1)).isNone) ++
  bad "queue" ((List.range 9).all fun p => (s.queue p).all fun t => task t fun x => x.kind == .queued p && ended x) ++
  bad "line" (s.line.all fun e => e.free.all fun t => task t fun x => (x.dead || x.kind != .sync) && ended x) ++
  bad "left" (pl.all fun (t, p) => match p with | .left _ => task t ended | _ => true) ++
  bad "dep" (pl.all fun (t, p) => match p with | .dep u => task t fun x => x.dead || x.code.any fun c => c.1 == some u | _ => true) ++
  bad "no more workers than made" (decide (s.withTask ≤ s.made)) ++
  bad "deps of a value" ((List.range s.nextTask).all fun t => (s.tasks t).all fun x => x.val.isNone || (x.deps.isEmpty && x.code.isNone)) ++
  bad "a dead one has no code" ((List.range s.nextTask).all fun t => (s.tasks t).all fun x => !x.dead || x.code.isNone) ++
  bad "nothing could start" (let q := s.locked; q.idle = 0 || !q.room || q.first.isNone) ++
  bad "promise" ((List.range s.nextTask).all fun t => (s.tasks t).all fun x => !x.promise || (x.code.isNone && !pl.any (·.1 == t))) ++
  bad "somewhere" ((List.range s.nextTask).all fun t => (s.tasks t).all fun x => x.val.isSome || x.promise || x.dead || pl.any (·.1 == t)) ++
  (List.range (s.nextTask + 1)).flatMap fun i => (s.threads i).elim [] fun h =>
    bad "frames" (framesFine s i h.frames && !h.frames.isEmpty) ++
    bad "code of what runs" (match h.frames with
      | .adds t t1 :: _ => task t fun x => x.dead || x.code.any fun c => c.1 == some t1
      | .runs (some t) _ :: _ | .looked t _ _ :: _ => task t (·.code.isNone)
      | .starts t :: _ => task t ended
      | _ => true) ++
    bad "code below" (h.frames.tail.all fun f => match f with | .runs (some t) _ | .looked t _ _ | .adds t _ => task t (·.code.isNone) | _ => true) ++
    bad "waits" (match h.waits, h.frames with
      | none, _ => !h.lends && !h.told
      | some ts, .runs c l :: _ => (match prog.act l with
        | .wait t _ => ts == [t] && (s.pool c || !h.lends) && (h.lends || !s.pool c || h.told)
        | .waitAny ts' _ => ts == ts' && !h.lends
        | _ => false) && (!h.told || ts.any s.has)
      | _, _ => false) ++
    bad "calm below" (h.frames.tail.all LFr.calm) ++
    bad "worker" (h.worker == (i != 0 && s.pool (some (i - 1)))) ++
    bad "its own task is not sync" (i == 0 || !(s.tasks (i - 1)).any (·.kind == .sync)) ++
    bad "asked" (!h.asked) ++
    bad "place given up" ((!h.lends || h.worker) && (h.ready || h.worker)) ++
    bad "waits in the pool" (match h.waits, h.frames with
      | some _, .runs c l :: fs => (match prog.act l with | .wait _ _ => (h.lends || h.told || !s.pool c) && (!h.lends || (s.pool c && fs.isEmpty)) | _ => true)
      | _, _ => true) ++
    bad "adds" (match h.frames with | .adds t t1 :: _ => decide (t1 < s.nextTask) && task t (·.val.isNone) | .looked t t1 _ :: _ => decide (t1 < s.nextTask) && task t (·.val.isNone) | _ => true)

/-- All states of slean's from here on, with the line in between, and those that aren't fine. -/
def fines (n : Nat) (ops : List Op) (most : Nat) : Nat × List String := Id.run do
  let s := line n ops
  let mut seen : Std.HashSet String := {}
  let mut todo := #[s]
  seen := seen.insert (keyLine s)
  let mut at_ := 0
  let mut bad : List String := []
  while h : at_ < todo.size do
    let s := todo[at_]
    at_ := at_ + 1
    for b in fine s ++ (fine s.locked).map ("locked: " ++ ·) do
      if !bad.contains b then bad := b :: bad
    for (_, s') in lineNexts s do
      let k := keyLine s'
      if !seen.contains k && seen.size < most then
        seen := seen.insert k
        todo := todo.push s'
  return (todo.size, bad)

end Tasks.Small

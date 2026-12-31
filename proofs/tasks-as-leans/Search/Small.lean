import Std.Data.HashMap
import Std.Data.HashSet
import TasksAsLeans.Statement

/-!
# Small programs, and all that can happen to them

`Small` is a language in which the programs of `tasks-in-order` can be said, each with a few threads. `ends` goes through all states that a manager's
steps can reach, and says whether there's one from which the program can't end any more: then some run of it hangs.
-/

namespace Tasks.Small

/-- What a program does, one after the other. References and variables are numbers; a variable has a task. -/
inductive Op where
  | set (r : Nat)
  /-- Look again and again until `r` is set. -/
  | until_ (r : Nat)
  /-- Never go on, until the process ends. -/
  | forever
  | spawn (x : Nat) (kind : Kind) (code : List Op)
  | map (x : Nat) (of : Nat) (kind : Kind) (code : List Op)
  /-- `bind` with a code that ends with the task in `y`. -/
  | bind (x : Nat) (of : Nat) (kind : Kind) (y : Nat)
  | promise (x : Nat)
  | resolve (x : Nat)
  | wait (x : Nat)
  | waitAny (x : Nat)
  /-- Look again and again until `x` has its value. -/
  | sees (x : Nat)
  /-- `IO.getTaskState`: go on if `x` has begun, and never if it hasn't. -/
  | begun (x : Nat)
  /-- The same, the other way round: go on if `x` waits, and never if it has begun. -/
  | notBegun (x : Nat)
  /-- `IO.hasFinished`, once: go on if `x` has its value, and never if it hasn't. -/
  | isOver (x : Nat)
  /-- The same, the other way round. -/
  | notOver (x : Nat)
  /-- Set `r`, unless the process has begun to end by now (`IO.checkCanceled`). -/
  | goesOn (r : Nat)
  /-- The last reference to `x` goes. -/
  | drop (x : Nat)
  /-- The process ends, and waits for all that's left. -/
  | exit
  | joined
deriving Repr, BEq, Hashable

structure L where
  ops : List Op
  vars : List (Nat × Tid)
  /-- With what task it ends, if with one. -/
  last : Option Nat := none
deriving BEq, Hashable

abbrev Mem := List Nat

def L.var (l : L) (x : Nat) : Tid := (l.vars.find? (·.1 == x)).elim 0 (·.2)
def L.next (l : L) : L := { l with ops := l.ops.tail }
def L.with_ (l : L) (x : Nat) (t : Tid) : L := { l.next with vars := (x, t) :: l.vars.filter (·.1 != x) }

def prog : Prog Mem L Unit where
  give _ := { ops := [], vars := [] }
  act l := match l.ops with
    | [] => match l.last with | none => .ret () | some y => .retTask (l.var y)
    | op :: _ => match op with
      | .set r => .mem fun m => some (if m.contains r then m else m ++ [r], l.next)
      | .until_ r => .mem fun m => if m.contains r then some (m, l.next) else none
      | .forever => .mem fun _ => none
      | .spawn x kind code => .spawn kind { ops := code, vars := l.vars } (l.with_ x)
      | .map x of kind code => .dep (l.var of) kind (fun _ => { ops := code, vars := l.vars }) (l.with_ x)
      | .bind x of kind y => .dep (l.var of) kind (fun _ => { ops := [], vars := l.vars, last := some y }) (l.with_ x)
      | .promise x => .promise (l.with_ x)
      | .resolve x => .resolve (l.var x) () l.next
      | .wait x => .wait (l.var x) fun _ => l.next
      | .waitAny x => .waitAny [l.var x] fun _ => l.next
      | .sees x => .peek (l.var x) fun v => if v.isSome then l.next else l
      | .drop x => .drop (l.var x) l.next
      | .exit => .shut { l.next with ops := .joined :: l.next.ops }
      | .joined => .join l.next
      | .begun x => .phase (l.var x) fun p => if p = .waiting then { l.next with ops := [.forever] } else l.next
      | .notBegun x => .phase (l.var x) fun p => if p = .waiting then l.next else { l.next with ops := [.forever] }
      | .isOver x => .peek (l.var x) fun v => if v.isSome then l.next else { l.next with ops := [.forever] }
      | .notOver x => .peek (l.var x) fun v => if v.isSome then { l.next with ops := [.forever] } else l.next
      | .goesOn r => .canceled fun ends => if ends then l.next else { l.next with ops := .set r :: l.next.ops }

/-- The main thread runs this, with `n` workers. -/
def official (n : Nat) (ops : List Op) : State Mem L Unit := Official.start n [] { ops, vars := [] }
def slean (n : Nat) (ops : List Op) : RSt Mem L Unit := Ring.start n [] { ops, vars := [] }
/-- With the line in between, for what the proof takes as so. -/
def line (n : Nat) (ops : List Op) : LSt Mem L Unit := Line.start n [] { ops, vars := [] }

/-- What may happen next, and by whose step. -/
def officialNexts (s : State Mem L Unit) : List (Official.Who × State Mem L Unit) :=
  ([Official.Who.looker, .idle, .new, .back] ++ (List.range (s.nextTask + 1)).map Official.Who.thread).filterMap fun w => (Official.moves prog s w).map (w, ·)
def nexts (r : RSt Mem L Unit) : List (Ring.Who × RSt Mem L Unit) :=
  (Ring.Who.back :: (List.range (r.s.nextTask + 1)).flatMap fun i => [.thread i, .gives i]).filterMap fun w => (Ring.moves prog r w).map (w, ·)
def lineNexts (s : LSt Mem L Unit) : List (Line.Who × LSt Mem L Unit) :=
  (Line.Who.back :: .line :: (List.range (s.nextTask + 1)).flatMap fun i => [.thread i, .gives i]).filterMap fun w => (Line.moves prog s w).map (w, ·)

/-- All that there is in a state, to know it again. (Threads that are over don't count.) -/
def key (s : State Mem L Unit) : String := Id.run do
  let frame : Frame L → String
    | .runs t l => s!"r{t}{hash l}"
    | .hands r => s!"h{r}"
    | .looked t t1 l => s!"l{t},{t1},{hash l}"
    | .adds t t1 => s!"a{t},{t1}"
    | .starts t => s!"b{t}"
  let mut out := s!"{s.mem} {s.nextTask} {s.shut} {s.made} {s.starting} {s.back} {s.lock == some .looker}"
  let mut threads := []
  for i in List.range (s.nextTask + 1) do
    if let some h := s.threads i then
      threads := s!"{h.frames.map frame}{h.waits}{h.lends}{h.told}{h.worker}{if s.lock = some (.thread i) then "L" else ""}{i}" :: threads
  out := out ++ s!"{threads.mergeSort}"
  for t in List.range s.nextTask do
    if let some x := s.tasks t then
      out := out ++ s!"|{x.val.isSome} {(x.code.map fun c => hash (c.2 (some ()))).getD 0} {x.deps} {x.canceled} {x.dead}"
  for p in List.range 9 do out := out ++ s!"q{s.queue p}"
  return out

/-- The same for slean's, with the line. -/
def keyLine (s : LSt Mem L Unit) : String := Id.run do
  let frame : LFr L → String
    | .runs t l => s!"r{t}{hash l}"
    | .hands r => s!"h{r}"
    | .looked t t1 l => s!"l{t},{t1},{hash l}"
    | .adds t t1 => s!"a{t},{t1}"
    | .starts t => s!"b{t}"
  let mut out := s!"{s.mem} {s.nextTask} {s.shut} {s.made} {s.back} {s.line.map fun e => (e.free, e.settle, e.waits, e.places)}"
  let mut threads := []
  for i in List.range (s.nextTask + 1) do
    if let some h := s.threads i then
      threads := s!"{h.frames.map frame}{h.waits}{h.lends}{h.told}{h.ready}{h.worker}{i}" :: threads
  out := out ++ s!"{threads.mergeSort}"
  for t in List.range s.nextTask do
    if let some x := s.tasks t then
      out := out ++ s!"|{x.val.isSome} {(x.code.map fun c => hash (c.2 (some ()))).getD 0} {x.deps} {x.canceled} {x.dead}"
  for p in List.range 9 do out := out ++ s!"q{s.queue p}"
  return out

def keyRing (r : RSt Mem L Unit) : String := s!"{r.c.queued} {r.c.above} {r.c.idle} {r.c.places} {r.c.isOver} {keyLine r.s}"

/-- The program has ended when its main thread is over. -/
def over (s : State Mem L Unit) : Bool := (s.threads 0).isNone
def overRing (r : RSt Mem L Unit) : Bool := (r.s.threads 0).isNone
def overLine (s : LSt Mem L Unit) : Bool := (s.threads 0).isNone

/-- All states that can be reached from `s`, each with the one that it was first reached from and by whose step; and for each those that lead to it. (`none`: more than `most`.) -/
def reach {S W : Type} (key : S → String) (over : S → Bool) (nexts : S → List (W × S)) (s : S) (most : Nat) : Option (Array (S × Option (Nat × W)) × Array (Array Nat)) := Id.run do
  let mut seen : Std.HashMap String Nat := {}
  let mut before : Array (Array Nat) := #[#[]]
  let mut all : Array (S × Option (Nat × W)) := #[(s, none)]
  seen := seen.insert (key s) 0
  let mut i := 0
  while h : i < all.size do
    let (s, _) := all[i]
    if !over s then
      for (w, s') in nexts s do
        let k := key s'
        match seen[k]? with
        | some j => before := before.modify j (·.push i)
        | none =>
          let j := all.size
          if j ≥ most then return none
          seen := seen.insert k j
          before := before.push #[i]
          all := all.push (s', some (i, w))
    i := i + 1
  return some (all, before)

/-- Which of them have a way to an end. -/
def canEnd (ends : Array Bool) (before : Array (Array Nat)) : Array Bool := Id.run do
  let mut good := ends
  let mut stack := (List.range ends.size).filter fun i => ends[i]!
  while !stack.isEmpty do
    match stack with
    | [] => break
    | i :: rest =>
      stack := rest
      for j in before[i]! do
        if !good[j]! then
          good := good.set! j true
          stack := j :: stack
  return good

/-- Of all states that can be reached: how many there are, how many have no way to the end, and the memories that there can be at the end: what was set, in
which order. (`none`: more than `most`.) -/
def ends {S W : Type} (mem : S → Mem) (key : S → String) (over : S → Bool) (nexts : S → List (W × S)) (s : S) (most : Nat) : Option (Nat × Nat × List Mem) := do
  let (all, before) ← reach key over nexts s most
  let last := all.map fun (s, _) => over s
  let memories : Std.HashSet Mem := all.foldl (fun m (s, _) => if over s then m.insert (mem s) else m) {}
  return (all.size, ((canEnd last before).filter (!·)).size, memories.toList)

/-- The memories that a run can stay with for good, without having come to the end: of the states from which no other memory can be reached, and no end. (Whoever hangs, hangs with one of these.) `none`: more than `most` states. -/
def stays {S W : Type} (mem : S → Mem) (key : S → String) (over : S → Bool) (nexts : S → List (W × S)) (s : S) (most : Nat) : Option (List Mem) := do
  let (all, before) ← reach key over nexts s most
  let goes := all.map fun (s, _) => over s || (nexts s).any fun (_, s') => mem s' != mem s
  let still := (canEnd goes before).zip all |>.filter fun (goes, _) => !goes
  return ((still.foldl (fun m (_, s, _) => m.insert (mem s)) ({} : Std.HashSet Mem))).toList

/-! ### The programs, with `n` workers of which all but one are busy for good -/

def busy (n : Nat) : List Op := (List.range (n - 1)).map fun i => .spawn (100 + i) (.queued 0) [.forever]

/-- `tasks_in_order.lean`: whoever has seen the end of what `a` waits for queues `b`, which can't come before `a`. -/
def inOrder (how : Nat) (see : Nat → Op) (n : Nat) : List Op := busy n ++ (match how with
  | 0 => [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .set 9, see 1]
  | 1 => [.spawn 1 (.queued 0) [.until_ 9], .map 3 1 .sync [], .map 2 3 (.queued 0) [.set 8], .set 9, see 3]
  | 2 => [.spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 8], .set 9, see 1]
  | 3 => [.promise 4, .spawn 5 (.queued 0) [], .bind 1 5 (.queued 0) 4, .map 2 1 (.queued 0) [.set 8], .resolve 4, see 1]
  | _ => [.promise 1, .map 2 1 (.queued 0) [.set 8], .spawn 5 .dedicated [.resolve 1], see 1]) ++ [.spawn 6 (.queued 0) [.until_ 8], .wait 6]

/-- `behind_sync.lean` -/
def behindSync (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 3 1 .sync [], .set 9, see 3,
  .spawn 6 (.queued 0) [.until_ 8], .wait 6]

/-- `together.lean`: of two that one end sets free the first one can queue nothing that comes before the second. -/
def together (kind : Kind) (n : Nat) : List Op := busy n ++ [.spawn 1 kind [.until_ 9], .map 2 1 (.queued 0) [.set 8],
  .map 3 1 (.queued 0) [.spawn 6 (.queued 0) [.until_ 8, .set 7]], .set 9, .until_ 7]

/-- `takes_before_wait_ends.lean` -/
def takesFirst (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 (.queued 0) [.spawn 2 (.queued 0) [], .spawn 3 (.queued 0) [.set 8], see 2, .until_ 8], .wait 1]

/-- `higher_but_later.lean` -/
def higher (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 8], .set 9, see 1,
  .spawn 6 (.queued 8) [.until_ 8], .wait 6]

/-- Whoever has seen a task's end finds the next one running. -/
def runsBy (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 8], .set 9, see 1, .begun 2]

/-- The same for a `sync` one that runs on the thread of what it waited for. -/
def runsSync (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.until_ 9], .map 2 1 .sync [.set 8], .set 9, see 1, .begun 2]

/-- Of two `sync` ones that one end sets free the second runs once the first one's end can be seen. -/
def secondSync (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.until_ 9], .map 2 1 .sync [.set 8], .map 3 1 .sync [], .set 9, see 3, .begun 2]

/-- What runs next by the time that an end is seen runs, though its last reference goes right after that. -/
def dropped (see : Nat → Op) (n : Nat) : List Op := busy n ++ [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 8], .set 9, see 1, .drop 2, .until_ 8]

/-- `place_left_empty.lean`, with two workers of which one was made: of two that one end sets free the second stays queued, and what's queued after it goes
first. (With one worker the program is empty: official Lean hangs there, too.) -/
def leftEmpty (n : Nat) : List Op := if n < 2 then [] else [.spawn 5 (.queued 0) [], .wait 5, .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.until_ 8],
  .map 3 1 (.queued 0) [.until_ 8], .set 9, .sees 1, .spawn 6 (.queued 8) [.set 8], .wait 6]

/-- Two ends in a row, and `a` waits for the second one's task: the second one's worker takes the last queued task before `a` has its place back, though
the value that `a` waits for was there while the first end was worked off. -/
def twoEnds (n : Nat) : List Op := if n < 2 then [] else busy (n - 1) ++ [.spawn 1 .dedicated [.until_ 10],
  .spawn 2 (.queued 0) [.spawn 3 (.queued 0) [.set 11, .sees 1], .until_ 11, .spawn 4 (.queued 0) [.set 10, .forever], .spawn 5 (.queued 0) [.set 8], .wait 3, .until_ 8, .set 7], .until_ 7]

/-- One end sets `n` tasks free, each of which waits for all of them, with `n` places and `k` workers made before (one of them ends that task). By running
it with four places official Lean hangs for `k` = 2 and 3 and doesn't for 1 and 4: it makes a new worker only if none is idle. -/
def allAtOnce (n k : Nat) : List Op := ((List.range k).map fun i => .spawn (90 + i) (.queued 0) (.set (20 + i) :: (List.range k).map fun j => .until_ (20 + j))) ++
  ((List.range k).map fun i => .wait (90 + i)) ++ [.spawn 1 (.queued 0) [.until_ 9]] ++
  ((List.range n).map fun i => .map (2 + i) 1 (.queued 0) (.set (30 + i) :: (List.range n).map fun j => .until_ (30 + j))) ++
  [.set 9] ++ (List.range n).map fun i => .wait (2 + i)

/-- All that's left runs when the process ends. -/
def atTheEnd (_ : Nat) : List Op := [.spawn 1 (.queued 0) [.until_ 9, .spawn 3 (.queued 0) [.set 7]], .map 2 1 .sync [.set 8], .map 4 2 (.queued 3) [.until_ 8, .set 6], .set 9, .exit]

/-! `late_*.lean`: something is queued as the process ends. One that has a thread of its own queues a task, and may wait for it: that one runs only if one of the workers is
still there. A worker's own task that queues one finds it itself. -/
def lateOwn (n : Nat) : List Op := (if n < 2 then [] else [.spawn 5 (.queued 0) [], .wait 5]) ++ [.spawn 1 .dedicated [.spawn 3 (.queued 0) [.set 7]], .exit]
def lateWaits (n : Nat) : List Op := (if n < 2 then [] else [.spawn 5 (.queued 0) [], .wait 5]) ++ [.spawn 1 .dedicated [.spawn 3 (.queued 0) [.set 7], .wait 3], .exit]
def lateBusy (_ : Nat) : List Op := [.spawn 1 (.queued 0) [.spawn 3 (.queued 0) [.set 7], .spawn 4 (.queued 0) [.set 8]], .exit]
def lateNested (_ : Nat) : List Op := [.spawn 1 (.queued 0) [.spawn 3 (.queued 0) [.set 7], .wait 3], .exit]
def lateBoth (_ : Nat) : List Op := [.spawn 1 (.queued 0) [.set 7], .spawn 2 .dedicated [.spawn 3 (.queued 0) [.set 8], .spawn 4 (.queued 0) [.set 9]], .exit]

/-- And one that's queued while the process hasn't begun to end, as whoever queues it finds after that, always runs. -/
def lateSeen (n : Nat) : List Op := (if n < 2 then [] else [.spawn 5 (.queued 0) [], .wait 5]) ++ [.spawn 1 .dedicated [.spawn 3 (.queued 0) [.set 7], .goesOn 8], .exit]
def lateSeen2 (n : Nat) : List Op := (if n < 2 then [] else [.spawn 5 (.queued 0) [], .wait 5]) ++
  [.spawn 1 .dedicated [.spawn 3 (.queued 0) [.set 7], .goesOn 8], .spawn 2 (.queued 0) [.spawn 4 (.queued 0) [.set 9], .goesOn 10], .exit]

/-- One that has a thread for itself hasn't begun as long as that thread hasn't got there: somebody may ask after it by then, or drop it, though what was queued after it has run. -/
def ownAsked (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.set 7], .spawn 2 (.queued 0) [.set 8], .wait 2, .begun 1, .set 9]
def ownDropped (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.set 7], .spawn 2 (.queued 0) [.set 8], .wait 2, .drop 1, .spawn 3 .dedicated [.set 9], .wait 3]
def ownAsked2 (n : Nat) : List Op := busy n ++ [.spawn 5 (.queued 0) [.until_ 9], .map 1 5 .dedicated [.set 7], .map 2 5 (.queued 0) [.set 8], .set 9, .wait 2, .begun 1]

/-- One waits for a task while that sets a second `sync` one free, which spins until the wait is over. -/
def betweenSync (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.until_ 9], .map 2 1 .sync [.until_ 8], .map 3 1 .sync [], .set 9, .wait 1, .set 8, .wait 2]

/-- One waits for the first of two `sync` ones, and the second one spins until that wait is over: the first one's end is through before the second one runs. -/
def betweenSync2 (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.until_ 9], .map 2 1 .sync [.until_ 8], .map 3 1 .sync [.until_ 7], .set 9, .set 7, .wait 3, .set 8, .wait 2]

/-- A `bind` whose inner task, a promise, gets its value just when the `bind` is about to wait for it. `die`: the `bind` may be gone by then. -/
def bindLate (kind : Kind) (die : Bool) (n : Nat) : List Op := busy n ++ [.promise 4, .spawn 5 .dedicated [], .bind 1 5 kind 4, .map 2 1 (.queued 0) [.set 8],
  .spawn 6 .dedicated [.resolve 4]] ++ (if die then [.drop 1, .wait 6] else [.wait 1, .wait 2])

/-- The same where not all workers are made yet: official Lean queues the rest of the `bind` though it's gone, and makes a worker for it. -/
def bindGone (kind : Kind) (_n : Nat) : List Op := [.promise 4, .spawn 5 .dedicated [], .bind 1 5 kind 4, .spawn 6 .dedicated [.resolve 4], .drop 1, .wait 6]

/-- `made_and_left_empty.lean`: all `n` workers are made, and one waits. One end sets `n` tasks free, and official Lean makes no worker for the last one, since
others are idle while it queues them: a place stays empty for whoever comes next. (With one worker the program hangs there, too.) -/
def madeLeftEmpty (n : Nat) : List Op := if n < 2 then [] else
  ((List.range n).map fun i => .spawn (90 + i) (.queued 0) (.set (20 + i) :: (List.range n).map fun j => .until_ (20 + j))) ++
  ((List.range n).map fun i => .wait (90 + i)) ++ [.promise 4, .spawn 5 (.queued 0) [.set 10, .wait 4], .until_ 10, .spawn 1 .dedicated [.until_ 9]] ++
  ((List.range n).map fun i => .map (40 + i) 1 (.queued 0) [.until_ 7]) ++ [.set 9, .wait 1, .spawn 6 (.queued 8) [.set 7], .until_ 7, .resolve 4]

/-- Three who waited for one task come back at once. -/
def threeBack (n : Nat) : List Op := busy n ++ [.spawn 1 .dedicated [.until_ 9], .spawn 2 (.queued 0) [.wait 1, .set 2], .spawn 3 (.queued 0) [.wait 1, .set 3],
  .spawn 4 (.queued 0) [.set 9, .wait 1, .until_ 2, .until_ 3], .wait 4]

def all : List (String × (Nat → List Op)) :=
  let sees : List (String × (Nat → Op)) := [("sees", .sees), ("wait", .wait), ("waitAny", .waitAny)]
  (sees.flatMap fun (w, see) => (["task", "sync", "dedicated", "bind", "promise"].zipIdx.map fun (k, i) => (s!"in order, {k}, {w}", inOrder i see)) ++
    [(s!"behind sync, {w}", behindSync see), (s!"higher but later, {w}", higher see), (s!"runs by then, {w}", runsBy see), (s!"sync runs by then, {w}", runsSync see), (s!"second sync, {w}", secondSync see), (s!"dropped, {w}", dropped see)]) ++
  [("together, task", together (.queued 0)), ("together, dedicated", together .dedicated), ("takes first, wait", takesFirst .wait), ("between two syncs", betweenSync), ("between two syncs, first", betweenSync2), ("late bind", bindLate (.queued 0) false), ("late bind, sync", bindLate .sync false), ("late bind, dedicated", bindLate .dedicated false), ("late bind, dies", bindLate (.queued 0) true), ("late bind, sync, dies", bindLate .sync true), ("late bind, gone", bindGone (.queued 0)), ("late bind, gone, dedicated", bindGone .dedicated), ("three back", threeBack), ("at the end", atTheEnd), ("late, own", lateOwn), ("late, waits", lateWaits), ("late, busy", lateBusy), ("late, nested", lateNested), ("late, both", lateBoth), ("late, seen", lateSeen), ("late, seen by two", lateSeen2), ("own, asked", ownAsked), ("own, dropped", ownDropped), ("own, asked, two", ownAsked2), ("left empty", leftEmpty), ("made, left empty", madeLeftEmpty), ("two ends", twoEnds)]

/-! ### Programs by chance -/

/-- The next number of a sequence, below `n`. -/
def rand (g : UInt64) (n : Nat) : Nat × UInt64 :=
  let g := g * 6364136223846793005 + 1442695040888963407
  ((g >>> 33).toNat % n, g)

/-- `m` steps of a program's code, in which the variables below `vars` are there, those in `proms` promises: only these
can be resolved. `deep`: whether it may start tasks. -/
partial def someOps : (deep m : Nat) → (vars : Nat) → (proms : List Nat) → (refs : Nat) → UInt64 → List Op × Nat × Nat × UInt64
  | _, 0, vars, _, refs, g => ([], vars, refs, g)
  | deep, m + 1, vars, proms, refs, g => Id.run do
    let (what, g) := rand g 16
    let (x, g) := rand g (max vars 1)
    let (r, g) := rand g (refs + 1)
    let (k, g) := rand g 8
    let kind : Kind := match k with | 0 => .dedicated | 1 | 2 => .sync | 3 => .queued 8 | _ => .queued 0
    let plain : Kind := match k with | 0 => .dedicated | 3 => .queued 8 | _ => .queued 0
    let has := 0 < vars
    let mut op : Op := .set refs
    let mut h := g
    let mut vars' := vars
    let mut refs' := refs + 1
    let mut proms' := proms
    if what < 4 && 0 < deep then
      let (n, g1) := rand g 3
      let (code, _, r1, g2) := someOps (deep - 1) (n + 1) vars proms (refs + 1) g1
      op := .spawn vars plain code; h := g2; vars' := vars + 1; refs' := max r1 (refs + 1)
    else if what < 7 && 0 < deep && has then
      let (n, g1) := rand g 3
      let (code, _, r1, g2) := someOps (deep - 1) n vars proms (refs + 1) g1
      op := .map vars x kind code; h := g2; vars' := vars + 1; refs' := max r1 (refs + 1)
    else if what = 14 && 1 < vars then op := .bind vars x kind ((x + 1 + r) % vars); vars' := vars + 1; refs' := refs
    else if what = 15 && has then op := .drop x; refs' := refs
    else if what = 7 then op := .promise vars; vars' := vars + 1; refs' := refs; proms' := vars :: proms
    else if what = 8 && !proms.isEmpty then op := .resolve (proms.getD (x % proms.length) 0); refs' := refs
    else if what = 9 && has then op := .wait x; refs' := refs
    else if what = 10 && has then op := .sees x; refs' := refs
    else if what = 11 && has then op := .waitAny x; refs' := refs
    else if what = 12 then op := .until_ r; refs' := refs
    else if what = 13 && has then op := .begun x; refs' := refs
    else if what = 13 || what = 3 then op := .goesOn refs
    let (rest, v, r, h') := someOps deep m vars' proms' refs' h
    return (op :: rest, v, r, h')

/-- A program by the number `i`. Every third one ends its process, and waits for what's left. -/
def chance (i : Nat) (len : Nat) : List Op := (someOps 2 len 0 [] 1 (UInt64.ofNat (i * 2654435761 + 12345))).1 ++ if i % 3 = 0 then [.exit] else []

end Tasks.Small

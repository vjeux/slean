import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The workers' pool with its pockets, access by access

What a session's queue has let begin lies with the task manager's workers (`Pool` in `engines/slean-rt-core/src/task_workers.rs`, spec 010 FR96), in a list with one lock, or, one claim at a time, in the pocket of the worker whose task has let it begin. `proofs/TaskWakeups.lean` proves
that none is left lying, of a model that takes each hold of that lock as one step, and each path through the code as its author read it. Here are small programs with that code as it's written, one access to what others can see after the other, in every order: `lake build pool`,
then `.lake/build/bin/pool FROM COUNT MOST [FORM]`.

**What there is:** the lock, and what it guards (`claims`, `coming`, who sleeps, who has a seat); `owed`, `coming` and `is_tight` as they were said last (`Pool::says`), for whoever hasn't the lock; each worker's pocket; and of each queue how many more may begin (`places`) and what's queued. A thread's
step is one access of these, and what it does by itself after that. A hold of the lock is several steps, since others look at what's said there and at the pockets meanwhile.

**What's asked of every state that can be reached:**
* once nobody has anything to do any more but tasks that go on for ever, and whoever looks on beside a chain of small ones that does (`Op.chain`), no pocket is full, and no claim is left that may run (`left`); in a program by itself (one queue, which lets no more run than there are seats) no claim is left at all;
* once the process has ended, no worker sleeps that hasn't left;
* and nobody goes round and round without a task's doing anything (`rounds`).

**Not here:** the clock (FR77, FR83: seats that are kept, tasks that take too long), a worker with a smaller stack, and what one processor sees of another one's writes (each access is `SeqCst`, or has a `SeqCst` fence beside it where it matters).
-/

namespace Tasks.Small.Pool

abbrev Tid := Nat

inductive Lends where | nothing | seat | place
deriving BEq, Hashable, Repr

/-- What a task does, one after the other; then it ends. -/
inductive Op where
  /-- It queues a task. -/
  | queue (t : Tid)
  /-- It waits until that one runs, without a word to the runtime. -/
  | until_ (t : Tid)
  /-- It waits for that one's end, and gives up its place and its seat (`Task.get`). -/
  | wait (t : Tid)
  /-- slean's own code waits in it until that one runs (`lending`): it gives up nothing, as it may not; or its seat; or its place in the queue as well. -/
  | lends (what : Lends) (t : Tid)
  /-- That one is a promise, which gets its value: nobody runs it. -/
  | resolve (t : Tid)
  /-- Each worker is told something, which it does before it runs anything else (`true`: `SWEEPS`), or before it sleeps. -/
  | tells (sweeps : Bool)
  /-- `main` alone: that session ends. What's queued there, and what has begun and has no thread, is `main`'s, and its other tasks sit on no seats. (Those that nobody else runs count as over by that.) -/
  | leaves (q : Nat)
  /-- `main` alone: the process ends, and waits for all workers. (`true`: what's queued begins by that. As if there were idle workers for it.) -/
  | shut (begins : Bool)
  | forever
  /-- It's one of a chain that has no end: each lets the next one begin, which lies in its pocket, and its worker goes on with that. They're so small that whoever looks there finds another one each time. (For programs with a seat for each task: a chain
  goes by the lock where a claim waits for one. It also does between a claim's being listed and somebody's being asked for it, and that isn't here.) -/
  | chain
deriving BEq, Hashable, Repr, Inhabited

structure Task where
  ops : List Op := []
  /-- What its end sets free. -/
  frees : List Tid := []
  /-- Whose queue it's in. -/
  queue : Nat := 0
deriving Repr, Inhabited

structure Prog where
  main : List Op
  tasks : Array Task
  seats : Nat := 2
  /-- How many tasks of each queue may run. -/
  most : Array Nat := #[2]
deriving Repr, Inhabited

/-- Each takes one rule away. -/
structure Form where
  /-- Who has come, finds no seat and lies down beside a full pocket gets up again and leaves the pocket as it is. -/
  goesRound : Bool := false
  /-- Whoever gives up no seat asks nobody who comes for what lay in its pocket. -/
  lendsInSilence : Bool := false
  /-- Who has come doesn't look into the pockets after it has said so: if it runs a claim; if it lies down; if it was told something. -/
  runsBlind : Bool := false
  liesDownBlind : Bool := false
  isToldBlind : Bool := false
  /-- Where the system refuses a thread, the pockets are emptied before it's said that one less comes. -/
  saysLate : Bool := false
  /-- Whoever puts something into its pocket asks nobody. -/
  asksNobody : Bool := false
  /-- The pockets are counted where it's asked whether there's a seat beyond all that are taken. -/
  countsPockets : Bool := false
  /-- Whoever has something to go on with goes on, whether a claim waits for a seat or not. -/
  neverAsks : Bool := false
  /-- Whoever ends a session asks nobody after that who comes for the seats that its tasks had. -/
  letsGoInSilence : Bool := false
  /-- A worker that finds nothing once the process ends leaves without a look into the pockets. -/
  leavesPockets : Bool := false
  /-- One that lies on the list, and finds something in a pocket, gets up only if nobody has told it anything meanwhile. -/
  forgetsIfTold : Bool := false
  /-- Who has come goes by how many pockets there were when it was asked for. -/
  countsEarly : Bool := false
  /-- Who looks on goes by how many pockets there were when it began. -/
  looksAtTheseOnly : Bool := false
  /-- The system may refuse a thread, so often. -/
  refuses : Nat := 0
deriving Repr, Inhabited

/-- A hold of the lock, up to where it says something. -/
inductive H where
  /-- `owes`: these are put into the list. -/
  | lists (cs : List Tid)
  /-- `wakes`: something is owed. -/
  | looks
  /-- `sees_to_pockets`. -/
  | sees
  /-- `gets`, from the top. -/
  | gets
  /-- The same for one that lies on the list of those that sleep, and has found something in a pocket. -/
  | getsUp
  /-- `answers`: its task has ended, and it has that to go on with. -/
  | asks (own : Option Tid)
  /-- `looks_on`: it has that from a pocket. -/
  | took (c : Tid)
  | waits | goesOn | lends (gives : Bool)
  /-- `does`: the system has refused the thread `w`. -/
  | refused (w : Nat)
  | tells (sweeps : Bool)
  /-- `lets_go_of`. -/
  | letsGo (q : Nat)
  /-- `Pool::ends`. -/
  | over
deriving BEq, Hashable, Repr

inductive I where
  | hold (h : H)
  /-- With the lock: `Pool::says`, one of the three; -/
  | says (what : Nat)
  /-- what lies in the pocket of that one is owed; -/
  | empties (w : Nat)
  /-- `has_no_pocket`: its own, which is empty; -/
  | givesPocket
  /-- `looks_in`; -/
  | looksIn (isAny : Bool)
  /-- after a refusal, whether anybody has to look again; -/
  | looksAgain
  /-- one that lay on the list and has put away what lay in pockets is on its way again; -/
  | upAgain
  /-- one that's the first in turn is this worker's, or it sleeps, or looks on; -/
  | next
  /-- the same for one whose task has just ended, which comes again if there's none; -/
  | nextFor
  /-- what lay in pockets is put away, and the claims of that session are the caller's; -/
  | takesAll (q : Nat)
  /-- the process ends, and what lay in pockets is put away: it comes again if anything is owed, and leaves for good if not; -/
  | leaves
  | unlocks
  /-- Without it: the queue's step for one that's queued. (Whether its session has ended is asked before that.) -/
  | queues (c : Tid)
  /-- `owes`, and into the pocket if there's nothing. -/
  | owes (cs : List Tid) | puts (c : Tid)
  /-- `wakes_if_owed`, `wakes`: who comes, whether its own pocket is full, whether anything is owed. -/
  | wakes | wakesAll | wakesPocket | wakesOwed
  /-- `does`: the thread `w` begins, or the system refuses it, for which there has to be one that computes (`true`: there's none, and it's waited for). -/
  | starts (w : Nat) (alone : Bool)
  /-- `looks_after`, and the same for one that lies on the list: into the first `n` pockets. -/
  | after (n : Nat) (lies : Bool) | afterAt (i n : Nat) (lies : Bool)
  | sleeps | looksOn (n : Nat)
  /-- `goes_on_with`: it takes what's in its pocket, and puts the other one there; `may_go_on`. -/
  | goesOnWith (own : Option Tid) | putsOwn (c : Tid) | mayGoOn (c : Option Tid)
  | begins (c : Tid)
  /-- It's parked until that has ended (`Task.get`), or runs. -/
  | parks (t : Tid) (ended : Bool)
  /-- Its place is free for another one of its queue (`begins_to_wait`); `wait_is_over`. -/
  | gives | back
  /-- `waits_for_all`. -/
  | waitsForAll
deriving BEq, Hashable, Repr

structure Th where
  mic : List I := []
  /-- What's left of its task, and which that is. -/
  ops : List Op := []
  task : Option Tid := none
  /-- 0: none; 1: it has one; 2: it has given it up; 3: its session has ended. -/
  seat : Nat := 0
  queue : Nat := 0
  owes : Bool := false
  /-- `Worker::has`: which pocket is its own, from 1 on; 0: none. -/
  has : Nat := 0
  /-- What lies there. -/
  pocket : Option Tid := none
  /-- It runs a chain, whose next one lies there: another one each time that somebody looks. -/
  chain : Bool := false
  /-- How many pockets there were when it was asked for, where that matters. -/
  noted : Nat := 0
  isCounted : Bool := true
  wasComing : Bool := false
  hasLooked : Bool := true
  /-- 0: it may sleep; 1: it comes; 2: it was told something. -/
  woken : Nat := 0
  /-- 0: nothing; 1: that it does before it sleeps; 2: `SWEEPS`. -/
  told : Nat := 0
  hasLeft : Bool := false
deriving BEq, Hashable, Repr, Inhabited

structure S where
  /-- The first one is `main`'s. -/
  threads : Array Th := #[]
  locked : Bool := false
  claims : List Tid := []
  coming : Nat := 0
  sleepers : List Nat := []
  sOwed : Nat := 0
  sComing : Nat := 0
  sTight : Bool := false
  places : Array Int := #[]
  queued : Array (List Tid) := #[]
  /-- 0: it hasn't begun, or has no thread yet; 1: it runs; 2: it has ended. -/
  at_ : Array Nat := #[]
  round : Nat := 0
  rounds : Array Nat := #[]
  refused : Nat := 0
  isOver : Bool := false
  isLeft : Array Bool := #[]
deriving BEq, Hashable, Repr, Inhabited

variable (p : Prog) (f : Form)

def S.th (s : S) (i : Nat) : Th := s.threads.getD i {}
def S.set (s : S) (i : Nat) (g : Th → Th) : S := { s with threads := s.threads.modify i g }
def queueOf (t : Tid) : Nat := (p.tasks.getD t {}).queue
def S.taken (s : S) : Nat := s.threads.foldl (fun n t => if t.seat = 1 then n + 1 else n) 0
def S.takenOf (s : S) (q : Nat) : Nat := s.threads.foldl (fun n t => if t.seat = 1 && t.queue = q then n + 1 else n) 0
def S.claimsOf (s : S) (q : Nat) : Nat := (s.claims.filter (queueOf p · = q)).length
def S.pockets (s : S) : Nat := s.threads.foldl (fun n t => if t.pocket.isSome then n + 1 else n) 0

/-- `Pocket::is_full`. -/
def Th.isFull (t : Th) : Bool := t.pocket.isSome || t.chain

/-- `All::pockets`: they go up to the highest that somebody has. -/
def S.numbers (s : S) : Nat := s.threads.foldl (fun n t => max n t.has) 0
/-- `All::has_a_pocket`: the first that nobody has. -/
def S.hasOne (s : S) (i : Nat) : S :=
  if (s.th i).has ≠ 0 then s else
  let free := ((List.range (s.numbers + 1)).map (· + 1)).find? fun k => s.threads.all (·.has ≠ k)
  s.set i fun t => { t with has := free.getD 1 }
/-- `All::has_no_pocket`. -/
def S.hasNone (s : S) (i : Nat) : S := s.set i fun t => { t with has := 0 }

/-- `All::has_seat`. -/
def S.hasSeat (s : S) (q : Nat) : Bool :=
  if s.taken < p.seats then true else
  if s.takenOf q ≠ s.taken || p.most.getD q 0 > p.seats then false else
  let mine : Int := s.takenOf q + s.claimsOf p q + if f.countsPockets then s.pockets else 0
  let running : Int := p.most.getD q 0 - s.places.getD q 0
  s.claimsOf p q > (mine - running)

/-- `All::next`: the first claim of the queue whose turn it is, if that has a seat. -/
def S.next (s : S) : Option Tid := do
  let qs := (List.range p.most.size).filter fun q => s.claimsOf p q ≠ 0
  let left (q : Nat) := s.isLeft.getD q false
  let before (a b : Nat) : Bool := if left a ≠ left b then left a else let (x, y) := (s.takenOf a, s.takenOf b); x < y || x = y && (s.rounds.getD a 0 < s.rounds.getD b 0 || s.rounds.getD a 0 = s.rounds.getD b 0 && a < b)
  let q ← qs.foldl (fun b q => match b with | none => some q | some b => if before q b then some q else some b) none
  if s.isOver || left q || s.hasSeat p f q then s.claims.find? (queueOf p · = q) else none

def S.isFree (s : S) : Bool := s.taken + s.claims.length < p.seats && !s.isOver
def S.isTight (s : S) : Bool := 0 < s.claims.length && s.coming = 0 || 0 < s.claims.length && p.seats < s.taken + s.claims.length

/-- `Pool::says`: what isn't as it was said last. -/
def says : List I := [.says 0, .says 1, .says 2]
def S.isSaid (s : S) : Nat → Bool
  | 0 => s.sOwed == s.claims.length
  | 1 => s.sComing == s.coming
  | _ => s.sTight == s.isTight p
def S.says (s : S) : Nat → S
  | 0 => { s with sOwed := s.claims.length }
  | 1 => { s with sComing := s.coming }
  | _ => { s with sTight := s.isTight p }

/-- `looks_in`: who's woken, or started. -/
def S.looksIn (s : S) (isAny : Bool) : S × List I :=
  if s.claims.isEmpty && !isAny || s.coming > 0 then (s, []) else
  if !isAny && (s.next p f).isNone then (s, []) else
  let noted := if f.countsEarly then s.numbers else 0
  match s.sleepers.getLast? with
  | some w => ({ s with sleepers := s.sleepers.dropLast, coming := s.coming + 1 }.set w fun t => { t with woken := 1, noted }, [])
  | none => ({ s with threads := s.threads.push { noted }, coming := s.coming + 1 }, [.starts s.threads.size (s.taken = 0)])

/-- `Queue::claims`, as far as it matters here: those begin for which there's a place. For `ends`, the first of them is the caller's. (Once the process ends only that one does.) -/
def S.begin (s : S) (q : Nat) (new : List Tid) (ends : Bool := false) : S × List Tid :=
  let all := s.queued.getD q [] ++ new
  let n := if s.isLeft.getD q false then all.length else if s.isOver then ends.toNat else (s.places.getD q 0).toNat
  let now := all.take n
  ({ s with queued := s.queued.set! q (all.drop n), places := s.places.modify q (· - now.length) }, now)

/-- What there's nothing to do for isn't a step. -/
def S.tidy (s : S) (i : Nat) : S := go (100) s
where go : Nat → S → S
  | 0, s => s
  | n + 1, s => match (s.th i).mic with
    | .says k :: mic => if s.isSaid p k then go n (s.set i fun t => { t with mic }) else s
    | .unlocks :: mic => go n ({ s with locked := false }.set i fun t => { t with mic })
    -- (its own one: nobody else puts anything there)
    | .empties w :: mic => if w = i && (s.th w).pocket.isNone then go n (s.set i fun t => { t with mic }) else s
    -- (whoever looks for it without the lock finds nothing there either way)
    | .givesPocket :: mic => go n ((s.hasNone i).set i fun t => { t with mic })
    | .wakes :: mic => if (s.th i).owes then s else go n (s.set i fun t => { t with mic })
    | _ => s

/-- What the thread `i` may do next. -/
def step (s : S) (i : Nat) : List S :=
  let th := s.th i
  let go (s : S) (l : List I) : List S := [(s.set i fun t => { t with mic := l ++ t.mic.drop 1 }).tidy p i]
  let me (s : S) (g : Th → Th) : S := s.set i g
  let q := th.queue
  -- `owes` and the question after it, for what was claimed for others
  let hands (others : List Tid) : List I := (if others.isEmpty then [] else [.owes others]) ++ [.wakes]
  let takes (s : S) (c : Tid) : S :=
    (me { s with claims := s.claims.erase c, round := s.round + 1, rounds := s.rounds.set! (queueOf p c) (s.round + 1) } fun t => { t with seat := if s.isLeft.getD (queueOf p c) false then 3 else 1, queue := queueOf p c }).hasOne i
  let n := s.threads.size
  -- how many pockets there are in this hold of the lock
  let pockets := if f.countsEarly then th.noted else s.numbers
  -- it does what it was told, without the lock, and comes again
  let isTold (s : S) : List S :=
    let was := (s.th i).wasComing
    let (s, l) := (me s fun t => { t with told := 0, wasComing := false }).looksIn p f false
    go s (says ++ [.unlocks] ++ l ++ (if was && !f.isToldBlind then [.after pockets false] else []) ++ [.hold .gets])
  -- (one after the other by their numbers)
  let allEmpty : List I := (List.range s.numbers).flatMap fun k => ((List.range n).filter fun w => (s.th w).has = k + 1).map .empties
  match th.mic with
  | .hold h :: _ =>
    if s.locked then [] else
    let s := { s with locked := true }
    match h with
    | .lists cs => go { s with claims := s.claims ++ cs } (says ++ [.unlocks])
    | .looks => go s [.looksIn false]
    | .sees => if s.coming = 0 && !s.isFree p then go s (says ++ allEmpty ++ [.looksIn false]) else go s [.looksIn (s.isFree p)]
    | .gets =>
      let s := if th.isCounted then me { s with coming := s.coming - 1 } fun t => { t with isCounted := false, wasComing := true } else s
      if th.told = 2 && !s.isOver then isTold s else go s [.next]
    | .getsUp =>
      if s.coming > 0 || f.forgetsIfTold && !s.sleepers.contains i then go s [.unlocks, .sleeps] else
      let up (s : S) := me { s with sleepers := s.sleepers.erase i, coming := s.coming + 1 } fun t => { t with hasLooked := false, isCounted := true, noted := if f.countsEarly then s.numbers else 0 }
      if f.goesRound || s.isFree p then go (up s) (says ++ [.unlocks, .hold .gets]) else go s (says ++ allEmpty ++ [.upAgain])
    | .asks own =>
      let s := me { s with claims := s.claims ++ own.toList } fun t => { t with seat := 0, task := none, hasLooked := false }
      go s [.empties i, .nextFor]
    | .took c => go { s with claims := s.claims ++ [c] } (says ++ [.unlocks, .hold .gets])
    | .waits => go (me s fun t => { t with seat := if t.seat = 1 then 2 else t.seat }) [.empties i, .givesPocket, .looksIn false]
    | .goesOn => go (if th.seat = 2 then (me s fun t => { t with seat := 1 }).hasOne i else s) [.looksIn false]
    | .lends gives =>
      let isGiven := gives && th.seat = 1
      let l := .empties i :: if isGiven then [.givesPocket] else []
      let s := if isGiven then me s fun t => { t with seat := 2 } else s
      if f.lendsInSilence then go s (l ++ says ++ [.unlocks]) else go s (l ++ [.looksIn false])
    | .tells sweeps =>
      let s := (List.range (n - 1)).foldl (fun s w =>
        let w := w + 1
        let s := if (s.th w).hasLeft then s else s.set w fun t => { t with told := max t.told (if sweeps then 2 else 1) }
        if s.sleepers.contains w then { s with sleepers := s.sleepers.erase w }.set w fun t => { t with woken := 2 } else s) s
      go s [.unlocks]
    | .letsGo q => go s (says ++ allEmpty ++ [.takesAll q])
    | .over => go (s.sleepers.foldl (fun s w => s.set w fun t => { t with woken := 2 }) { s with isOver := true, sleepers := [] }) [.looksIn false]
    | .refused w =>
      let s := { s with coming := s.coming - 1 }.set w fun t => { t with hasLeft := true }
      go s (if f.saysLate then allEmpty ++ [.looksAgain] else says ++ allEmpty ++ [.looksAgain])
  | .says k :: _ => go (s.says p k) []
  | .empties w :: _ => match (s.th w).pocket with
    | none => go s []
    | some c => go ({ s with claims := s.claims ++ [c] }.set w fun t => { t with pocket := none }) []
  | .givesPocket :: _ => go (s.hasNone i) []
  | .looksIn isAny :: _ => let (s, l) := s.looksIn p f isAny; go s (says ++ [.unlocks] ++ l)
  | .looksAgain :: _ => if s.sleepers.isEmpty && s.taken > 0 then go s (says ++ [.unlocks]) else go s [.looksIn false]
  | .upAgain :: _ => go (me { s with sleepers := s.sleepers.erase i, coming := s.coming + 1 } fun t => { t with hasLooked := false, isCounted := true }) (says ++ [.unlocks, .hold .gets])
  | .takesAll q :: _ =>
    let s := { s with claims := s.claims.filter (queueOf p · ≠ q), at_ := s.claims.foldl (fun a c => if queueOf p c = q then a.set! c 2 else a) s.at_, threads := s.threads.map fun t => if t.queue = q && (t.seat = 1 || t.seat = 2) then { t with seat := 3 } else t }
    if f.letsGoInSilence then go s (says ++ [.unlocks]) else go s [.looksIn false]
  | .leaves :: _ =>
    if !s.claims.isEmpty then go s [.unlocks, .hold .gets] else
    let (s, l) := (me s fun t => { t with hasLeft := true, wasComing := false }).looksIn p f false
    go s (says ++ [.unlocks] ++ l)
  | .nextFor :: _ =>
    match if th.told = 2 && !s.isOver then none else s.next p f with
    | some c =>
      let (s, l) := (takes s c).looksIn p f false
      go s (says ++ [.unlocks] ++ l ++ [.begins c])
    | none => let (s, l) := (s.hasNone i).looksIn p f false; go s (says ++ [.unlocks] ++ l ++ [.hold .gets])
  | .next :: _ =>
    match s.next p f with
    | some c =>
      let (s, l) := (me (takes s c) fun t => { t with wasComing := false }).looksIn p f false
      go s (says ++ [.unlocks] ++ l ++ (if th.wasComing && !f.runsBlind then [.after pockets false] else []) ++ [.begins c])
    | none =>
      if s.isOver then go s (if f.leavesPockets then [.leaves] else says ++ allEmpty ++ [.leaves]) else
      if th.told ≠ 0 then isTold s else
      if !th.hasLooked && s.claims.isEmpty && s.coming = 0 then go (me { s with coming := s.coming + 1 } fun t => { t with hasLooked := true, isCounted := true, noted := if f.countsEarly then s.numbers else 0 }) (says ++ [.unlocks, .looksOn (if f.looksAtTheseOnly then s.numbers else 0)]) else
      let s := me { s with sleepers := s.sleepers ++ [i] } fun t => { t with woken := 0, wasComing := false }
      let (s, l) := s.looksIn p f false
      go s (says ++ [.unlocks] ++ l ++ if th.wasComing && !f.liesDownBlind then [.after pockets true] else [.sleeps])
  | .unlocks :: _ => go { s with locked := false } []
  | .queues c :: _ => let (s, now) := s.begin (queueOf p c) [c]; go s (hands now)
  | .owes cs :: _ =>
    let s := me s fun t => { t with owes := true }
    match cs with
    | [c] => if th.has ≠ 0 && !s.sTight && queueOf p c = q then go s [.puts c] else go s [.hold (.lists cs)]
    | _ => go s [.hold (.lists cs)]
  | .puts c :: _ => if th.pocket.isNone then go (me s fun t => { t with pocket := some c }) [] else go s [.hold (.lists [c])]
  | .wakes :: _ =>
    if !th.owes then go s [] else
    let s := me s fun t => { t with owes := false }
    if f.asksNobody then go s [] else go s [if s.sComing = 0 then .wakesPocket else .wakesOwed]
  | .wakesAll :: _ => go s [if s.sComing = 0 then .wakesPocket else .wakesOwed]
  | .wakesPocket :: _ => go s [if th.isFull then .hold .sees else .wakesOwed]
  | .wakesOwed :: _ => go s (if s.sOwed > 0 then [.hold .looks] else [])
  | .starts w alone :: _ =>
    let gives := go (s.set w fun t => { t with mic := [.hold .gets] }) []
    let refuses := if s.refused < f.refuses && !alone then go { s with refused := s.refused + 1 } [.hold (.refused w)] else []
    gives ++ refuses
  | .after n lies :: _ => go s (if s.sComing = 0 then [.afterAt 1 n lies] else if lies then [.sleeps] else [])
  | .afterAt j n lies :: _ =>
    if j > n then go s (if lies then [.sleeps] else []) else
    if s.threads.any fun t => t.has = j && t.isFull then go s [.hold (if lies then .getsUp else .sees)] else go s [.afterAt (j + 1) n lies]
  | .sleeps :: _ => if th.woken = 0 then [] else go (me s fun t => { t with isCounted := th.woken = 1, hasLooked := t.hasLooked && th.woken ≠ 1, woken := 0 }) [.hold .gets]
  | .looksOn those :: _ =>
    if s.sOwed > 0 then go s [.hold .gets] else
    let its := (List.range n).filter fun w => !f.looksAtTheseOnly || (s.th w).has ≤ those
    let takes := its.filterMap fun w => (s.th w).pocket.map fun c => (w, c)
    -- (as long as others fill their pockets again and again it goes on looking, for good if they have no end)
    if takes.isEmpty then if its.any fun w => (s.th w).chain then [] else go s [.hold .gets] else
    takes.flatMap fun (w, c) => go (s.set w fun t => { t with pocket := none }) [.hold (.took c)]
  -- (it has a pocket: its task computed)
  | .goesOnWith own :: _ => match th.pocket with
    | none => go s [.mayGoOn own]
    | some c => go (me s fun t => { t with pocket := none }) ((own.toList.map .putsOwn) ++ [.wakes, .mayGoOn (some c)])
  | .putsOwn c :: _ => go (me s fun t => { t with pocket := some c, owes := true }) []
  | .mayGoOn c :: _ => match c with
    | some c => if s.sTight && !f.neverAsks || th.told = 2 then go s [.hold (.asks (some c))] else go s [.begins c]
    | none => go s [.hold (.asks none)]
  | .begins c :: _ => go (me { s with at_ := s.at_.set! c 1 } fun t => { t with ops := (p.tasks.getD c {}).ops, task := some c, queue := queueOf p c }) []
  | .parks t ended :: _ => if s.at_.getD t 0 ≥ (if ended then 2 else 1) then go s [] else []
  | .gives :: _ =>
    let (s, now) := { s with places := s.places.modify q (· + 1) }.begin q []
    go s (if now.isEmpty then [] else [.owes now])
  | .waitsForAll :: _ => if (List.range (n - 1)).all fun w => (s.th (w + 1)).hasLeft then go s [] else []
  | .back :: _ => go { s with places := s.places.modify q (· - 1) } []
  | [] =>
    if i ≠ 0 && th.task.isNone then [] else
    let next (s : S) (l : List I) : List S := [(me s fun t => { t with ops := t.ops.drop 1, mic := l }).tidy p i]
    match th.ops with
    | op :: _ => match op with
      | .queue t => if s.isLeft.getD (queueOf p t) false then next { s with at_ := s.at_.set! t 2 } [] else next s [.queues t]
      | .leaves q =>
        next { s with isLeft := s.isLeft.set! q true, queued := s.queued.set! q [], at_ := (s.queued.getD q []).foldl (fun a c => a.set! c 2) s.at_ } [.hold (.letsGo q)]
      | .until_ t => if s.at_.getD t 0 ≥ 1 then next s [] else []
      | .wait t =>
        if s.at_.getD t 0 ≥ 2 then next s [] else
        if i = 0 then [] else
        next s [.gives, .hold .waits, .parks t true, .back, .hold .goesOn]
      | .lends what t =>
        if i = 0 then (if s.at_.getD t 0 ≥ 1 then next s [] else []) else
        match what with
        | .nothing => next s [.hold (.lends false), .parks t false]
        | .seat => next s ([.hold (.lends true)] ++ (if f.lendsInSilence then [.wakesAll] else []) ++ [.parks t false, .hold .goesOn])
        | .place => next s [.hold (.lends true), .gives, if f.lendsInSilence then .wakesAll else .wakes, .parks t false, .back, .hold .goesOn]
      | .resolve t => next { s with at_ := s.at_.set! t 2 } []
      | .tells sweeps => next s [.hold (.tells sweeps)]
      | .shut begins =>
        let (s, now) := if begins then ({ s with queued := s.queued.map fun _ => [] }, s.queued.toList.flatten) else (s, [])
        next { s with isOver := s.isOver } ((if now.isEmpty then [] else [.owes now]) ++ [.hold .over, .waitsForAll])
      | .forever => []
      -- (the first one that it lets begin: it asks who comes for that)
      | .chain => if th.chain || th.has = 0 then [] else [(me s fun t => { t with chain := true, owes := true, mic := [.wakes] }).tidy p i]
    | [] =>
      if i = 0 then [] else
      -- its end: what it sets free is queued, and the first that begins of its own queue is its own
      let t := th.task.getD 0
      let free := (p.tasks.getD t {}).frees
      let (its, others) := free.partition (queueOf p · = q)
      let (s, now) := { s with places := s.places.modify q (· + 1), at_ := s.at_.set! t 2 }.begin q its true
      let (s, now2) := others.foldl (fun (s, l) t => let (s, m) := s.begin (queueOf p t) [t]; (s, l ++ m)) (s, [])
      let l := (if now.length > 1 then [.owes (now.drop 1)] else []) ++ (if now2.isEmpty then [] else [.owes now2]) ++ [.wakes, .goesOnWith now.head?]
      [(me s fun t => { t with mic := l, ops := [] }).tidy p i]

def start : S :=
  { threads := #[{ ops := p.main }], places := p.most.map (Int.ofNat ·), queued := p.most.map fun _ => [], at_ := p.tasks.map fun _ => 0, rounds := p.most.map fun _ => 0, isLeft := p.most.map fun _ => false }

/-- Two states that differ only in what nobody asks for. -/
def known (s : S) : S := { s with
  round := 0, rounds := let l := s.rounds.toList.mergeSort; s.rounds.map fun r => (l.takeWhile (· < r)).eraseDups.length }

def nexts (s : S) : List S := (List.range s.threads.size).flatMap fun i => (step p f s i).map known

/-- Nobody has anything to do any more, and that's still there: a full pocket, or a claim that may run; in a program by itself any claim. -/
def left (s : S) : Option String :=
  if s.threads.any (·.pocket.isSome) then some "a pocket is full" else
  if s.isOver && (List.range s.threads.size).any (fun w => w ≠ 0 && !(s.th w).hasLeft && (s.th w).task.isNone) then some "a worker sleeps beside the end" else
  if s.claims.isEmpty then none else
  if s.locked then some "somebody has the lock" else
  -- (where the system has refused a thread, one waits for a task that computes, if nobody sleeps: FR91)
  if s.refused > 0 && s.sleepers.isEmpty && s.taken > 0 then none else
  if (s.next p f).isSome then some "a claim may run" else
  if p.most.size = 1 && p.most.getD 0 0 ≤ p.seats && s.refused = 0 then some "a claim is left in a program by itself" else none

structure Found where
  all : Nat
  left : Option (String × S)
  /-- A state from which somebody can go round and round without anything that a task does. -/
  rounds : Option S

/-- Whether a step was a task's: it has begun, ended, or done something else of its own. -/
def isATasks (s s' : S) : Bool := s.at_ != s'.at_ || (List.range s.threads.size).any fun i => (s.th i).ops.length ≠ (s'.th i).ops.length

/-- Of all states that can be reached. (`none`: more than `most`.) -/
def search (most : Nat) : Option Found := Id.run do
  let s0 := known (start p)
  let mut seen : Std.HashMap S Nat := {}
  let mut all : Array S := #[s0]
  -- the steps that aren't a task's
  let mut to : Array (List Nat) := #[]
  seen := seen.insert s0 0
  let mut bad : Option (String × S) := none
  let mut i := 0
  while h : i < all.size do
    let s := all[i]
    let ns := nexts p f s
    if ns.isEmpty then if bad.isNone then bad := (left p f s).map (·, s)
    let mut mine := []
    for s' in ns do
      let isIts := isATasks s s'
      match seen[s']? with
      | some j => if !isIts then mine := j :: mine
      | none =>
        let j := all.size
        if j ≥ most then return none
        seen := seen.insert s' j
        all := all.push s'
        if !isIts then mine := j :: mine
    to := to.push mine
    i := i + 1
  -- what's left once those are taken off, again and again, from which no such step leads on: whoever is in a round stays
  let mut into : Array (List Nat) := .replicate all.size []
  let mut out : Array Nat := to.map (·.length)
  for h : j in [0:to.size] do for k in to[j] do into := into.modify k (j :: ·)
  let mut done : Array Nat := (Array.range all.size).filter fun j => out[j]! = 0
  let mut k := 0
  while h : k < done.size do
    for j in into[done[k]]! do
      out := out.modify j (· - 1)
      if out[j]! = 0 then done := done.push j
    k := k + 1
  let round := if done.size = all.size then none else (Array.range all.size).find? fun j => out[j]! ≠ 0
  return some { all := all.size, left := bad, rounds := round.map (all[·]!) }

end Tasks.Small.Pool

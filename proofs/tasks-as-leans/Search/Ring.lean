import Search.Small

/-!
# The queue for Lean's tasks as a ring, access by access

A task manager without one lock around everything (spec 010 FR114), for small programs in all their states, beside official Lean's (`Official.lean`). `lake build ring`, then
`.lake/build/bin/ring FROM COUNT LENGTH MOST [FORM]`: the programs of `RingMain.lean` (with `FROM` = 0) and `COUNT` by chance, `LENGTH` steps long, with at most `MOST` states each. With `bursts` behind that it's `COUNT` programs in which several tasks are set free at once, and with
`backs` programs in which tasks wait and come back while others end.

**What there is:** one word: `tail`, whether it's open, and one number (`over`): how many more tasks there are than may run, so how many ordinary ones are queued, live and nobody's yet, or, below 0, how many more may begin; `head`; the slots, and a map for whoever
finds his slot full; `anyGone`; each unfinished task's own lock; and the queue's lock, which guards all else: how many are queued and how many more may run (`queued`, `places`), how many workers are idle, the urgent ones, the places of dead ones that nobody has drawn
(`gone`) or freed (`graves`). Each access is a step; what's done with the queue's lock while the word is open is seen by nobody. This is `Queue` of `task_queue.rs`, function by function.

**How it goes** (`Form` as it is by itself):

1. *Closed is the word where no urgent one is queued, and for each task that may still begin there's an idle worker* (`closes`). So no worker has to be made, nothing is queued as long as one may begin, and one number says both. Then who queues `n` adds `n` places and `n` to the
   number in one step (`adds`): as many begin by that as it was below 0, for others, and that's all.
   *Where nothing is queued and more may begin than workers are idle* another word is closed, with these two numbers (`begins_at_once`). Who queues one by itself, or ends a task and sets one or none free, changes them in one step, or finds that they stay as they are.
   What was queued has begun by that, by its own address, without a place.
2. *Open: all goes by the lock.* Whoever takes that while the word is closed exchanges it for an open one, and works out by the number how many are queued, how many may begin and how many are idle (`opens`). Whoever adds to an open one has done nothing, and does it with the lock,
   from the start. In that one hold his tasks get their places, it's asked whether a worker is idle, workers are made, and for each idle one that may run something is claimed (`claims`). So the order of the places is that in which Lean's rule for workers was asked. (Where that was
   two steps, a task could wait for good that stock Lean always starts.)
3. *An end of a worker's task* adds one less than it sets free, whatever the number is: if one is queued by that, it's his; else he's idle, and what he has set free is for others, or one of it for him, as he's there. (Until Dec 29, 2026, the word was closed only where just as many ran as
   may, and an end that found nothing had taken one off all the same: he put it back with the lock (`takesFirst`). A task could wait for good then that stock Lean always starts. Whoever ended in between went past his own task, since he saw one less than there was, and by the time it was
   put back others had come back from a wait and had the place.)
4. *The order in an end* (`hands`): its own lock; that change; the tasks say which place they have; its value; what's claimed for others and for itself is drawn; the word is closed again, and the lock given back; what's claimed is the others'; the slots; and only then a `sync`
   task that it runs itself. Whoever queues one does the same.
5. *What's claimed is drawn at once* (`draws`), by whoever claims, and dead ones' places on the way: whether one is dead he asks after he has drawn it, by `anyGone`, and if that's not 0 by the list. The memory of dead ones is freed later, by a thread that has no lock and has handed
   in everything of its own (`takes`).
6. *A queued task whose last reference goes* (`kills`): with its own lock and the queue's, whether it's claimed. If it isn't, its closure is taken, its place is noted as gone, and `queued` is one less. An urgent one is taken out of the list. If it's still on its way, or claimed and
   not drawn, whoever kills it waits for that.
7. *Whoever finds no value in a task* looks whether its end is under way (its own lock), and waits for that: it has freed its place and claimed others by then.
8. *A task's state* (`has_begun`): `head`, then `anyGone`, then the word; with the lock if something is gone or it's open.

*Nobody waits for a thread that's yet to come:* whoever is at something with the queue gets to the end of it by himself and by others who are at such things (`Found.needs`). So who comes for what's claimed, and when, is a question of its own.

Each other field of `Form` takes one of these away or puts something else in its place, and `RingMain.lean` has a program for each that hangs with it or ends otherwise. (The slot's two words are one step here. Told is everybody who's idle:
who wakes whom isn't asked.)

**Not here:** the end of the process (`is_over`), more than one session (`leaves`, and two queues' locks at once), that several tasks share a lock of their own (which is why dead ones are freed later: whoever kills one waits with its lock until all that's claimed is drawn), the event loop, a thread that the system refuses, how large the word's numbers may get, and what one processor sees of
another one's writes.
-/

namespace Tasks.Small
deriving instance Inhabited, Repr for L
end Tasks.Small

namespace Tasks.Small.Ring

/-- Each field but the first takes one rule away, or puts something else in its place. -/
structure Form where
  slots : Nat := 4
  /-- The word is closed only where just as many run as may. An end takes one off the number all the same if there's none for it, puts it back once it has the lock, and ends there. -/
  takesFirst : Bool := false
  /-- Whoever opens the word doesn't work out how many are idle by then. -/
  keepsIdle : Bool := false
  /-- It's closed also where there are fewer idle workers than tasks that may begin. -/
  closesShort : Bool := false
  /-- An addition to an open word counts. -/
  countsVoid : Bool := false
  /-- Whoever takes the lock leaves the word closed. -/
  staysClosed : Bool := false
  /-- Where none is idle as somebody queues, a worker is made for each that waits, and not only for each of his. -/
  makesAll : Bool := false
  slotsFirst : Bool := false
  /-- Whoever finds no value in a task takes it for one that isn't over, though its end may be under way. -/
  notOverEarly : Bool := false
  /-- Who asks for a state reads the word before he asks whether anything is gone. -/
  wordFirst : Bool := false
  /-- Whoever draws a place asks whether anything is gone before he draws it. -/
  asksFirst : Bool := false
  /-- What's claimed is drawn by the thread that comes for it. -/
  drawsLate : Bool := false
  /-- The other word is closed also where something is queued. -/
  freeBesideQueued : Bool := false
  /-- One that's queued by itself takes no idle worker, for all that the other word says. -/
  beginsKeepsIdle : Bool := false
  /-- An end that sets one free where none is idle leaves the other word as it is: so official Lean's one more worker, made for that one, isn't counted. -/
  endsKeepsIdle : Bool := false
deriving Repr

inductive Fr where
  | runs (t : Option Tid) (l : L)
  | hands (rest : List Tid)
  | looked (t t1 : Tid) (l : L)
  | adds (t t1 : Tid)
  | starts (t : Tid)
deriving BEq, Hashable, Repr

/-- What a thread does with the counts: it queues, its task has ended and it takes the next one, or its task waits for another one. -/
inductive How where | queues | ends | waits
deriving BEq, Hashable, Repr

/-- What's handed in at once (`Hands`). -/
structure H where
  ord : List Tid := []
  urgent : List (Tid × Nat) := []
  how : How := .queues
  /-- The rest of a `bind` that's dead: only what queueing it does for the workers. -/
  extra : Nat := 0
  /-- It's an end, of a worker's task or another one's. -/
  isEnd : Bool := false
  /-- (`takesFirst`.) It has queued these before, less one: that one is put back. -/
  add : Int := 0
deriving BEq, Hashable, Repr

/-- What was claimed: an ordinary one at a place, or an urgent one. -/
inductive C where | place (p : Nat) | urgent (t : Tid)
deriving BEq, Hashable, Repr

/-- For whom a place is drawn: for somebody who's yet to come, or for the ending worker itself. -/
inductive To where | other | own
deriving BEq, Hashable, Repr

inductive I where
  -- the queue's lock, and the word
  | locks | unlocks | opens | closes
  -- one that was claimed for others is his who's at his task's end, if there's none for him: he's there
  | picks
  -- `hands`
  | free (h : H) | freeAdds (h : H) | freeSwaps (h : H) (places : Int) (idle : Nat) | claimed (t : Tid) | adds (h : H) | claims (h : H) | says (l : List Tid) | stores (t : Tid) (sync : Option Tid) | begins | puts (t : Tid) | owes | threads (l : List Tid) | takesOwn
  -- `draws`
  | head (to : To) | any (p : Nat) (to : To) (isSome : Option Bool) | isGone (p : Nat) (to : To)
  -- `takes`
  | takes (c : C) | reads (p : Nat) | buries (p : Nat) | killed (t : Tid) | runs (t : Tid) | drawsNow
  -- the rest of `Task.get`, and its end
  | parks (t : Tid) | back
  -- `kills`
  | kLoop (t : Tid) | kWord (t : Tid) (p : Nat) | kDone (t : Tid)
  -- `IO.getTaskState`
  | sAsk (t : Tid) | sHead (t : Tid) (p : Nat) | sAny (t : Tid) (p : Nat) | sWord (t : Tid) (p : Nat) (isAnyGone : Bool) | sList (t : Tid) (p : Nat) | sListed (t : Tid) | saysIt (waits : Bool)
deriving BEq, Hashable, Repr

structure Th where
  id : Nat
  mic : List I := []
  frames : List Fr := []
  worker : Bool := false
  waits : Option Tid := none
  lends : Bool := false
  /-- It has the queue's lock. -/
  has : Bool := false
  /-- What it has claimed for others and hasn't handed on, and how many it has yet to draw. -/
  others : List C := []
  more : Nat := 0
  /-- What it has claimed for itself: an ordinary one that it has yet to draw is `none`. -/
  own : Option (Option C) := none
  /-- Nobody has come for that yet. -/
  isToCome : Bool := false
deriving BEq, Hashable, Repr

structure Tk where
  kind : Kind
  val : Bool := false
  code : Option L := none
  deps : List Tid := []
  /-- Whose value its closure reads. -/
  of : Option Tid := none
  dead : Bool := false
  promise : Bool := false
  /-- It's on its way to the queue, or there: the bit in its closure's word. -/
  marked : Bool := false
  /-- `Where`: the place that it says it has. -/
  place : Option Nat := none
  /-- What its maker knows alone: which place it has. -/
  drawn : Nat := 0
  /-- It says "begins" or "claimed": a `sync` one that an end runs next, or an urgent one that's claimed. -/
  begins : Bool := false
  claimed : Bool := false
  /-- Somebody has its own lock: an end, or whoever kills it. -/
  locked : Bool := false
deriving BEq, Hashable, Repr

structure S where
  mem : Mem := []
  tasks : Array Tk := #[]
  threads : List Th := []
  -- the word; and `tail` and `queued` as the lock guards them while it's open
  isOpen : Bool := true
  /-- The other word is closed: it has `places` and `idle`. -/
  isFree : Bool := false
  tail : Nat := 0
  over : Int := 0
  queued : Int := 0
  head : Nat := 0
  slots : Array (Option (Nat × Tid)) := #[]
  map : List (Nat × Tid) := []
  anyGone : Nat := 0
  -- the queue's lock, and what else it guards
  locked : Bool := false
  idle : Nat := 0
  places : Int := 0
  /-- The urgent ones, each with its priority. -/
  list : List (Tid × Nat) := []
  gone : List Nat := []
  graves : List Nat := []
  /-- A task read a value that wasn't there, or somebody didn't find what has to be there. -/
  bad : Bool := false
deriving BEq, Hashable, Repr

variable (f : Form)

def S.tk (s : S) (t : Tid) : Tk := s.tasks.getD t { kind := .queued 0 }
def S.set (s : S) (t : Tid) (g : Tk → Tk) : S := { s with tasks := s.tasks.modify t g }
/-- A thread that comes for something that's claimed: which one is open, so nobody asks for its number. -/
def comes (l : List I) : Th := { id := 1000, mic := l, worker := true }
def S.with_ (s : S) (t : Th) : S := { s with threads := t :: s.threads }
/-- `deactivate_task_core`: it's dead, and so are those that wait for it, and nobody has its lock any more. (Its closure is taken before that, unless it has begun.) -/
def S.dies (s : S) (t : Tid) : S :=
  let d := (s.tk t).deps
  let s := s.set t fun x => { x with dead := true, deps := [], locked := false }
  d.foldl (fun s d => s.set d fun x => { x with dead := true, code := none }) s
/-- How many places from `p` on are gone. -/
def S.g (s : S) (p : Nat) : Nat := (s.gone.filter (· ≥ p)).length
def S.has (s : S) (t : Tid) : Bool := s.list.any (·.1 == t)
def S.countsGone (s : S) : S := { s with anyGone := s.gone.length }

/-- Into the slot of that place, or into the map if that isn't empty yet. -/
def S.put (s : S) (p : Nat) (x : Tid) : S :=
  let k := p % s.slots.size
  if (s.slots[k]!).isNone then { s with slots := s.slots.set! k (some (p, x)) } else { s with map := (p, x) :: s.map }

/-- What's put for that place, once it's there. -/
def S.read (s : S) (p : Nat) : Option (S × Tid) :=
  let k := p % s.slots.size
  match s.slots[k]!, s.map.find? (·.1 == p) with
  | some (q, x), e => if q == p then some ({ s with slots := s.slots.set! k none }, x) else e.map fun e => ({ s with map := s.map.erase e }, e.2)
  | none, e => e.map fun e => ({ s with map := s.map.erase e }, e.2)

/-- The most urgent one of the list, and of those the oldest. -/
def S.first (s : S) : Option (S × Tid) :=
  let best := s.list.foldl (fun b x => max b x.2) 0
  (s.list.find? (·.2 == best)).map fun x => ({ s with list := s.list.erase x }, x.1)
def S.firsts (s : S) : Nat → S × List Tid
  | 0 => (s, [])
  | n + 1 => match s.first with
    | some (s, t) => let (s, l) := s.firsts n; (s, t :: l)
    | none => (s, [])

/-- `Queue::claims`, one step of Lean's: `new` were queued in it, and the caller does `how`: the urgent ones that were claimed for others, how many ordinary ones, and what the ending worker has got. -/
def S.claims (s : S) (how : How) (new : Nat) : S × List Tid × Nat × Option (Option Tid) := Id.run do
  let mut above : Int := s.list.length
  let mut queued := s.queued
  let mut idle : Int := s.idle
  let mut places := s.places
  if how == .waits then
    places := places + 1
    if idle == 0 then idle := idle + 1
  -- (it's below 0 with `takesFirst` alone)
  let there (queued : Int) := if f.takesFirst then max queued 0 else queued
  let new := if f.makesAll && new ≠ 0 then max new (there queued + above).toNat else new
  if idle == 0 then idle := idle + max (min (new : Int) places) 0
  let begins := min (min (there queued + above) idle) (max places 0)
  let first := min begins above
  idle := idle - begins; places := places - begins; above := above - first; queued := queued - (begins - first)
  let mut own : Option Bool := none
  if how == .ends then
    places := places + 1
    if places > 0 && above + there queued > 0 then
      own := some (above > 0)
      places := places - 1
      if above > 0 then above := above - 1 else queued := queued - 1
    else idle := idle + 1
  let s := { s with queued, idle := idle.toNat, places }
  -- (the caller gets the most urgent one: he's there)
  let (s, mine) : S × Option (Option Tid) := match own with
    | some true => match s.first with | some (s, t) => (s, some (some t)) | none => ({ s with bad := true }, none)
    | some false => (s, some none)
    | none => (s, none)
  let (s, l) := s.firsts first.toNat
  return (s, l, (begins - first).toNat, mine)

/-- What an end or a hand-in does with the queue (`hands`), in this order. -/
def hands (h : H) (value : Option (Tid × Option Tid)) (threads : List Tid) : List I :=
  let store := match value with | some (t, d) => [I.stores t d] | none => []
  let puts := h.ord.map .puts
  (if !h.urgent.isEmpty then [I.locks, .opens, .claims h] else if h.ord.isEmpty && h.extra = 0 && h.how == .queues then [] else if h.extra = 0 && h.ord.length ≤ 1 then [.free h] else [.adds h]) ++ (if h.ord.isEmpty then [] else [.says h.ord]) ++
  (if f.slotsFirst then puts else []) ++ store ++ [.begins, .closes, .unlocks] ++ (if h.how == .ends then [.picks] else []) ++ [.owes] ++ (if f.slotsFirst then [] else puts) ++ (if threads.isEmpty then [] else [.threads threads]) ++ [.takesOwn]

/-- The thread hands these in, or ends with them (`hands_on`). -/
def S.hands (s : S) (ts : List Tid) (value : Option (Tid × Option Tid)) (own late : Bool) : S × List I :=
  let live := ts.filter fun t => !(s.tk t).dead
  let extra := if late then (ts.filter fun t => (s.tk t).dead && (s.tk t).kind.isQueued).length else 0
  let s := live.foldl (fun s t => s.set t fun x => { x with marked := true, place := none, drawn := 0 }) s
  let kind (t : Tid) := (s.tk t).kind
  let urgent := live.filterMap fun t => match kind t with | .queued 0 => none | .queued p => some (t, p) | _ => none
  let h : H := { ord := live.filter fun t => kind t == .queued 0, urgent, how := if own then .ends else .queues, extra, isEnd := value.isSome || own }
  (s, Ring.hands f h value (live.filter fun t => kind t == .dedicated))

def left : List Fr → List (List Tid) × List Fr
  | .hands r :: fs => let (r', fs) := left fs; (r :: r', fs)
  | fs => ([], fs)

def S.isSync (s : S) (t : Tid) : Bool := !(s.tk t).dead && (s.tk t).kind == .sync

def S.upTo (s : S) : List (List Tid) → List Tid × Option (Tid × List (List Tid))
  | [] => ([], none)
  | l :: ls => match l.span fun t => !s.isSync t with
    | (now, t :: rest) => (now, some (t, rest :: ls))
    | (now, []) => let (now', r) := S.upTo s ls; (now ++ now', r)

/-- An end, or (`v` none) the next thing after one: `t` gets its value (`step`). -/
def S.ends (s : S) (th : Th) (fs : List Fr) (v : Option Tid) : S × Th :=
  let fs := match v with | some t => .hands (s.tk t).deps :: fs | none => fs
  let s := match v with | some t => s.set t fun x => { x with locked := true } | none => s
  let (lists, below) := left fs
  let (now, rest) := s.upTo lists
  match rest with
  | some (d, rest) =>
    let l := (s.tk d).code.getD default
    let s := s.set d fun x => { x with begins := v.isSome, code := if v.isSome then x.code else none }
    let (s, mic) := s.hands f now (v.map (·, some d)) false false
    (s, { th with mic, frames := .runs (some d) l :: (rest.map .hands ++ below) })
  | none =>
    let (s, mic) := s.hands f now (v.map (·, none)) (below.isEmpty && th.worker) false
    (s, { th with mic, frames := below })

/-- A place for whoever it was drawn for. -/
def gets (th : Th) (to : To) (p : Nat) : Th := match to with
  | .other => { th with others := th.others ++ [.place p] }
  | .own => { th with own := some (some (.place p)) }

/-- What there's nothing to do for isn't a step. -/
def tidy (th : Th) : Th := go (th.mic.length + 1) th
where go : Nat → Th → Th
  | 0, th => th
  | n + 1, th => match th.mic with
    | .unlocks :: mic | .closes :: mic => if th.has then th else go n { th with mic }
    | .picks :: mic => match th.own, th.others with
      | none, c :: others => go n { th with mic, own := some (some c), others }
      | _, _ => go n { th with mic }
    | .owes :: mic => if th.others.isEmpty then go n { th with mic } else th
    | .begins :: mic => if th.others.isEmpty && th.more = 0 && th.own.isNone then go n { th with mic } else th
    | .takesOwn :: mic => match th.own with
      | none => go n { th with mic }
      | some c => { th with own := none, mic := (match c with | some c => [.takes c] | none => [.head .own, .takesOwn]) ++ mic }
    | _ => th

/-- The thread `th` makes its next step, beside those in `s`. -/
def step (s : S) (th : Th) : Option S := Id.run do
  let go (s : S) (th : Th) : Option S := some (s.with_ (tidy th))
  match th.mic with
  | i :: mic =>
    let th := { th with mic }
    let next (s : S) (l : List I) := go s { th with mic := l ++ mic }
    let places (s : S) (l : List Tid) : S := { l.zipIdx.foldl (fun s (t, i) => s.set t fun x => { x with drawn := s.tail + i }) s with tail := s.tail + l.length }
    -- what's queued has begun by that: it says so, and nobody draws a place for it
    let without (s : S) (h : H) : Option S :=
      let rest := mic.filter fun | .says _ | .begins | .closes | .unlocks | .picks | .puts _ => false | _ => true
      match h.ord.head? with
      | none => go s { th with mic := rest }
      | some t => if h.how == .ends then go s { th with mic := .claimed t :: rest, own := some (some (.urgent t)) } else go s { th with mic := .claimed t :: rest, others := [.urgent t] }
    let looksAtFree (s : S) (h : H) : Option S :=
      if !s.isFree then next s [.adds h] else
      if h.ord.isEmpty then next s [.freeAdds h] else
      if h.how == .ends && (s.places = 0 || 0 < s.idle || f.endsKeepsIdle) then without s h else
      if h.how != .ends && s.places ≤ 0 then next s [.adds h] else
      next s [.freeSwaps h s.places s.idle]
    match i with
    | .locks => return if s.locked then none else go { s with locked := true } { th with has := true }
    | .unlocks => return go { s with locked := false } { th with has := false }
    | .opens =>
      -- (its two numbers are what the lock guards from now on)
      if s.isFree then return next { s with isFree := false } []
      if s.isOpen then return next s []
      if f.takesFirst then return next { s with isOpen := !f.staysClosed, queued := s.over } []
      let may := max (-s.over) 0
      let idle := if f.keepsIdle then s.idle else (s.idle + (may - s.places)).toNat
      return next { s with isOpen := !f.staysClosed, queued := max s.over 0, places := may, idle } []
    | .closes =>
      let isShort := if f.takesFirst then s.places ≠ 0 else s.places < 0 || (s.idle : Int) < s.places && !f.closesShort
      if isShort || !s.list.isEmpty then
        return next { s with isOpen := true, isFree := !f.takesFirst && (s.idle : Int) < s.places && (s.queued = 0 || f.freeBesideQueued) && s.list.isEmpty } []
      -- (what the lock guards is worked out again by whoever opens it)
      return next { s with isOpen := false, over := s.queued - s.places, queued := 0 } []
    | .picks => return none
    -- `begins_at_once`: a look at the other word, and what's done to it. (Whoever finds it changed since does so by what it is by then.)
    | .free h => return looksAtFree s h
    | .freeAdds h => if s.isFree then return without { s with places := s.places + 1, idle := s.idle + 1 } h else return next s [.adds h]
    | .freeSwaps h p i =>
      if !s.isFree || s.places ≠ p || s.idle ≠ i then return looksAtFree s h
      if h.how == .ends then return without { s with idle := 1 } h
      return without { s with places := p - 1, idle := if f.beginsKeepsIdle then i else i - 1 } h
    | .claimed t => return next (s.set t fun x => { x with claimed := true }) []
    -- `hands`
    | .adds h =>
      let n : Int := h.ord.length
      if s.isOpen && !(f.countsVoid && h.how == .queues) then return next s [.locks, .opens, .claims h]
      let was := s.over
      let s := { places s h.ord with over := was + n - if h.how == .ends then 1 else 0 }
      if f.takesFirst && h.how == .ends && was + n ≤ 0 then return next s [.locks, .opens, .claims { how := .ends, isEnd := true, add := 1 }]
      let more := if f.takesFirst then 0 else (min n (max (-was) 0)).toNat
      return go s { th with more, own := if h.how == .ends && was + n > 0 then some none else none }
    | .claims h =>
      let n := h.ord.length
      let s := { places s h.ord with queued := s.queued + n + h.add, list := s.list ++ h.urgent }
      let (s, l, more, own) := s.claims f h.how (n + h.urgent.length + h.extra)
      return go s { th with others := l.map .urgent, more, own := own.map (·.map .urgent) }
    | .says l => return next (l.foldl (fun s t => s.set t fun x => { x with place := some x.drawn }) s) []
    | .stores t d =>
      let s := s.set t fun x => { x with val := true, code := none, deps := [], locked := false }
      return next (match d with | some d => s.set d fun x => { x with begins := false, code := none } | none => s) []
    | .begins =>
      let urgent := th.others ++ (match th.own with | some (some c) => [c] | _ => [])
      let s := urgent.foldl (fun s c => match c with | .urgent t => s.set t fun x => { x with claimed := true } | _ => s) s
      if f.drawsLate then return go { s with threads := (List.replicate th.more { comes [.drawsNow] with isToCome := true }) ++ s.threads } { th with more := 0 }
      let own := match th.own with | some none => true | _ => false
      return go s { th with more := 0, own := if own then none else th.own, mic := List.replicate th.more (.head .other) ++ (if own then [.head .own] else []) ++ mic }
    | .puts t => return next (s.put (s.tk t).drawn t) []
    | .owes => return go (th.others.foldl (fun s c => s.with_ { comes [.takes c] with isToCome := true }) s) { th with others := [] }
    | .threads l => return next (l.foldl (fun s t => s.with_ { id := t + 1, frames := [.starts t] }) s) []
    | .takesOwn => return go s th
    -- `draws`
    | .head to =>
      if f.asksFirst && !th.has then return next s [.any 0 to (some (s.anyGone != 0))]
      return next { s with head := s.head + 1 } (if th.has then [.isGone s.head to] else [.any s.head to none])
    | .any p to isSome =>
      let (s, p) := if isSome.isSome then ({ s with head := s.head + 1 }, s.head) else (s, p)
      if (isSome.getD (s.anyGone != 0)) then return next s [.locks, .isGone p to, .unlocks]
      return go s (gets th to p)
    | .isGone p to =>
      if !s.gone.contains p then return go s (gets th to p)
      let s := { s with gone := s.gone.erase p }.countsGone
      return next { s with graves := p :: s.graves } [.head to]
    -- `takes`
    | .takes c =>
      let c' := match c with | .place p => I.reads p | .urgent t => .runs t
      return go { s with graves := [] } { th with isToCome := false, mic := s.graves.map .buries ++ c' :: mic }
    | .buries p => return (s.read p).bind fun (s, t) => next s [.killed t]
    | .killed t => return if (s.tk t).dead && !(s.tk t).locked then next s [] else none
    | .reads p => return (s.read p).bind fun (s, t) => next s [.runs t]
    | .runs t => match (s.tk t).code with
      | none => return go { s with bad := true } th
      | some l =>
        let bad := match (s.tk t).of with | some p => !(s.tk p).val | none => false
        let s := s.set t fun x => { x with code := none, begins := false, claimed := true }
        return go { s with bad := s.bad || bad } { th with id := t + 1, frames := [.runs (some t) l] }
    | .drawsNow => return go s { th with isToCome := false, mic := [.head .own, .takesOwn] }
    -- the rest of `Task.get`, and its end
    | .parks t => return go (s.set t fun x => { x with locked := false }) { th with waits := some t, lends := true }
    | .back => return next { s with places := s.places - 1 } []
    -- `kills`
    | .kLoop t =>
      let x := s.tk t
      if s.has t then
        -- (with the lock, and the word open since there's one in the list)
        if s.locked then return none
        return go (({ s with list := s.list.filter (·.1 != t), locked := true } : S).set t fun x => { x with code := none }) { th with has := true, mic := .closes :: .unlocks :: .kDone t :: mic }
      if x.claimed || x.code.isNone then return next s [.kDone t]
      match x.place with
      | some p => return next s (if s.head > p then [.kDone t] else [.locks, .opens, .kWord t p])
      | none => return none
    | .kWord t p =>
      if (s.tail : Int) - p - s.g p ≤ s.queued then return next ({ s with gone := p :: s.gone, queued := s.queued - 1 }.countsGone.set t fun x => { x with code := none }) [.closes, .unlocks, .kDone t]
      return next s [.closes, .unlocks, .kLoop t]
    | .kDone t => return next (s.dies t) []
    -- `IO.getTaskState`
    | .sAsk t =>
      let x := s.tk t
      if x.begins || !x.val && x.locked && !f.notOverEarly then return none
      if x.val || x.code.isNone || x.claimed then return next s [.saysIt false]
      if !x.marked || x.kind == .dedicated then return next s [.saysIt true]
      if s.has t then return next s [.sListed t]
      match x.place with
      | some p => return next s [.sHead t p]
      | none => return none
    | .sHead t p => return next s [if s.head > p then .saysIt false else if f.wordFirst then .sWord t p false else .sAny t p]
    | .sAny t p => return next s [if f.wordFirst then (if s.anyGone = 0 then .saysIt true else .sWord t p true) else .sWord t p (s.anyGone != 0)]
    | .sWord t p any =>
      if any || s.isOpen then return next s [.locks, .opens, .sList t p]
      return next s (if (s.tail : Int) - p ≤ max s.over 0 then [if f.wordFirst then .sAny t p else .saysIt true] else [.sAsk t])
    | .sList t p => return next s [.closes, .unlocks, if (s.tail : Int) - p - s.g p ≤ s.queued then .saysIt true else .sAsk t]
    | .sListed t => return if s.locked then none else next s (if s.has t then [.saysIt true] else [.sAsk t])
    | .saysIt w => match th.frames with
      | .runs c l :: fs =>
        let goesOn := match l.ops with | .notBegun _ :: _ => w | _ => !w
        return go s { th with frames := .runs c (if goesOn then l.next else { l.next with ops := [.forever] }) :: fs }
      | _ => return none
  | [] =>
  if let some t := th.waits then
    if !(s.tk t).val then return none
    match th.frames with
    | .runs c l :: fs =>
      return go s { th with waits := none, lends := false, frames := .runs c l.next :: fs, mic := if th.lends then [.locks, .opens, .back, .closes, .unlocks] else [] }
    | _ => return none
  let ends (s : S) (th : Th) (fs : List Fr) (v : Option Tid) : Option S := let (s, th) := s.ends f th fs v; go s th
  match th.frames with
  | [] => return none
  | .hands r :: fs => return ends s th (.hands r :: fs) none
  | .looked t t1 l :: fs =>
    if (s.tk t).locked then return none
    if (s.tk t).dead then return ends s th fs none
    return go (s.set t fun x => { x with code := some l, marked := false, claimed := false, place := none }) { th with frames := .adds t t1 :: fs }
  | .adds t t1 :: fs =>
    if (s.tk t1).locked then return none
    let last := fs.isEmpty && th.worker
    if !(s.tk t1).val then return go (s.set t1 fun x => { x with deps := t :: x.deps }) { th with frames := fs, mic := if last then hands f { how := .ends, isEnd := true } none [] else [] }
    if (s.tk t).kind == .sync then match (s.tk t).code with
      | some l => return go (s.set t fun x => { x with code := none }) { th with frames := .runs (some t) l :: fs }
      | none => return ends s th fs none
    let (s, mic) := s.hands f [t] none last true
    return go s { th with mic, frames := fs }
  | .starts t :: fs => match (s.tk t).code with
    | none => return ends s th fs none
    | some l => return go (s.set t fun x => { x with code := none }) { th with frames := .runs (some t) l :: fs }
  | .runs c l :: fs =>
    let on (s : S) (l : L) := go s { th with frames := .runs c l :: fs }
    let never : L := { l.next with ops := [.forever] }
    -- a task that's new, queued or `sync` where what it waits for is over
    let handIn (s : S) (x : Nat) (t : Tid) : Option S :=
      let l := l.with_ x t
      if (s.tk t).kind == .sync then go (s.set t fun x => { x with code := none }) { th with frames := .runs (some t) ((s.tk t).code.getD default) :: .runs c l :: fs } else
      let (s, mic) := s.hands f [t] none false false
      go s { th with mic, frames := .runs c l :: fs }
    let new (s : S) (t : Tk) : S × Tid := ({ s with tasks := s.tasks.push t }, s.tasks.size)
    let dep (x of : Nat) (kind : Kind) (code : L) : Option S :=
      let t1 := l.var of
      if (s.tk t1).locked then none else
      let (s, t) := new s { kind, code := some code, of := some t1 }
      if (s.tk t1).val then handIn s x t else on (s.set t1 fun x => { x with deps := t :: x.deps }) (l.with_ x t)
    let isOver (x : Nat) (then_ : Bool → L) : Option S :=
      let k := s.tk (l.var x)
      if !k.val && k.locked && !f.notOverEarly then none else on s (then_ k.val)
    match l.ops with
    | [] => match c with
      | none => return if fs.isEmpty then some s else go s { th with frames := fs }
      | some t =>
        if let some y := l.last then if !(s.tk (l.var y)).val then return go s { th with frames := .looked t (l.var y) { ops := [], vars := [] } :: fs }
        if (s.tk t).locked then return none
        return ends s th fs (if (s.tk t).dead then none else some t)
    | op :: _ => match op with
      | .set r => return on { s with mem := if s.mem.contains r then s.mem else s.mem ++ [r] } l.next
      | .until_ r => return if s.mem.contains r then on s l.next else none
      | .forever => return none
      | .spawn x kind code => return let (s, t) := new s { kind, code := some { ops := code, vars := l.vars } }; handIn s x t
      | .map x of kind code => return dep x of kind { ops := code, vars := l.vars }
      | .bind x of kind y => return dep x of kind { ops := [], vars := l.vars, last := some y }
      | .promise x => return let (s, t) := new s { kind := .queued 0, promise := true }; on s (l.with_ x t)
      | .resolve x =>
        let k := s.tk (l.var x)
        if k.val then return on s l.next
        return if k.locked || !k.promise then none else ends s th (.runs c l.next :: fs) (some (l.var x))
      | .wait x =>
        let t := l.var x
        if (s.tk t).val then return on s l.next
        if (s.tk t).locked then return none
        if !c.any fun c => (s.tk c).kind.isQueued then return go s { th with waits := some t }
        return go (s.set t fun x => { x with locked := true }) { th with mic := [.locks, .opens, .claims { how := .waits }, .begins, .closes, .unlocks, .owes, .parks t] }
      | .waitAny x => return go s { th with waits := some (l.var x) }
      | .sees x => return if (s.tk (l.var x)).val then on s l.next else none
      | .isOver x => return isOver x fun v => if v then l.next else never
      | .notOver x => return isOver x fun v => if v then never else l.next
      | .begun x | .notBegun x => return go s { th with mic := [.sAsk (l.var x)] }
      | .drop x =>
        let t := l.var x
        let k := s.tk t
        if k.locked then return none
        if k.val || k.dead then return on s l.next
        if k.begins && k.kind == .sync || k.code.isNone && !k.promise then return on (s.set t fun x => { x with dead := true }) l.next
        if !k.marked || k.kind == .dedicated then return on ((s.set t fun x => { x with code := none }).dies t) l.next
        return go (s.set t fun x => { x with locked := true }) { th with mic := [.kLoop t], frames := .runs c l.next :: fs }
      | .goesOn _ | .exit | .joined => return none

/-- The same state whoever of the workers is which, and without what nobody asks for any more. -/
def known (s : S) : S :=
  let over (th : Th) := th.mic.isEmpty && th.frames.isEmpty && th.waits.isNone
  { s with
    threads := ((s.threads.filter (!over ·)).map fun (th : Th) => if th.frames.isEmpty && th.worker then { th with id := 1000 } else th).mergeSort fun a b => a.id < b.id || a.id == b.id && hash a ≤ hash b
    map := s.map.mergeSort fun a b => a.1 ≤ b.1
    gone := s.gone.mergeSort
    graves := s.graves.mergeSort }

/-- What may come next, and whether it's a step of something with the queue that a thread is at. -/
def nexts (s : S) : List (Bool × S) := (List.range s.threads.length).filterMap fun i => match s.threads[i]? with
  | none => none
  | some th => (step f { s with threads := s.threads.eraseIdx i } th).map fun s => (!th.isToCome && !th.mic.isEmpty, known s)
/-- Nobody is at anything with the queue. -/
def isQuiet (s : S) : Bool := s.threads.all fun th => th.isToCome || th.mic.isEmpty

def start (n : Nat) (ops : List Op) : S := { places := n, slots := .replicate f.slots none, threads := [{ id := 0, frames := [.runs none { ops, vars := [] }] }] }
/-- The main thread is over. -/
def isOver (s : S) : Bool := !s.threads.any (·.id == 0)

/-- Nobody is at anything with the queue, and there's something in a slot whose place was drawn long ago: nobody will ever take that out, and the slot is lost for all later places. -/
def leaves (s : S) : Bool :=
  s.graves.isEmpty && s.threads.all (fun th => th.mic.isEmpty && th.others.isEmpty && th.own.isNone && th.more = 0) &&
    (s.slots.any (fun x => x.any (·.1 < s.head)) || s.map.any (·.1 < s.head))

structure Found where
  all : Nat
  /-- How many of them have no way to the end. -/
  hang : Nat
  /-- The memories that there can be at the end. -/
  memories : List Mem
  /-- A task read a value that wasn't there. -/
  bad : Bool
  leaves : Bool
  /-- The memories that a run can stay with for good, without having come to the end. -/
  stays : List Mem
  /-- How many there are in which somebody can't get to the end of what he's at with the queue unless a thread comes for something that's claimed. That may take long, if there's a seat for it at all. -/
  needs : Nat

/-- Of all states that can be reached. (`none`: more than `most`.) -/
def ends (s : S) (most : Nat) : Option Found := Id.run do
  let mut seen : Std.HashMap S Nat := {}
  let mut before : Array (Array Nat) := #[#[]]
  let mut within : Array (Array Nat) := #[#[]]
  let mut all : Array S := #[s]
  -- (whether a step of it brings another memory)
  let mut goes : Array Bool := #[]
  seen := seen.insert s 0
  let mut i := 0
  while h : i < all.size do
    let s := all[i]
    let mut goesOn := isOver s
    if !isOver s then
      for (isIn, s') in nexts f s do
        if s'.mem != s.mem then goesOn := true
        match seen[s']? with
        | some j =>
          before := before.modify j (·.push i)
          if isIn then within := within.modify j (·.push i)
        | none =>
          let j := all.size
          if j ≥ most then return none
          seen := seen.insert s' j
          before := before.push #[i]
          within := within.push (if isIn then #[i] else #[])
          all := all.push s'
    goes := goes.push goesOn
    i := i + 1
  let last := all.map isOver
  let memories : Std.HashSet Mem := all.foldl (fun m s => if isOver s then m.insert s.mem else m) {}
  let still := ((canEnd goes before).zip all).foldl (fun (m : Std.HashSet Mem) (goes, s) => if goes then m else m.insert s.mem) {}
  let count (l : Array Bool) := (l.filter (!·)).size
  return some { all := all.size, hang := count (canEnd last before), memories := memories.toList, bad := all.any (·.bad), leaves := all.any leaves, stays := still.toList, needs := count (canEnd (all.map fun s => isOver s || isQuiet s) within) }

end Tasks.Small.Ring

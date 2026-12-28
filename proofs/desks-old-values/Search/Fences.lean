import Search.Weak
/-! # Which fence is for what

The desks (`slean_base::desks`) with memory orders as the code has them, and each of its fences left out by itself. What lies there is on a desk or in the queue; whoever puts it down wakes one, whoever
finds nothing lies down, whoever gives a place or a run's room back looks whether somebody could have it. Each item stays with whoever has begun it: so all have to be begun, each by another thread. -/
open Weak
namespace Fences

/-- The fences, by where they are; each can be left out. -/
structure Form where
  /-- `wakes`: between what's put down and the word with the places. -/
  wakes : Bool := true
  /-- `wakes`: between "nobody comes after all" and the look at the list of those that sleep. -/
  back : Bool := true
  /-- `arrives`: between "I'm there" and whatever comes next. -/
  arrives : Bool := true
  /-- `Sleeper::lies_down`: between its place and its last look. -/
  lies : Bool := true
  /-- `looks_for_one`: between a place, or a run's room, that's given back and the look at what lies there. -/
  looks : Bool := true
  /-- `Queue::puts`: between the count of what the run has there and its room. -/
  puts : Bool := true
  /-- `Run::has_more_room`: between its room and that count. -/
  gives : Bool := true
deriving Repr

def PLACES := 0
def ROOM := 1
def QUEUED := 2
def HIGH := 3
def DESK := 4
-- locks: the queue's, the sleepers', the desk's; and behind them what each that's woken gets with that
def QL := 0
def SL := 1
def DL := 2

inductive I where
  | fence | place (by_ : Int)
  -- the maker's: on his desk, or into the queue
  | puts | counted | lockQ | counts | roomThere | sets (v : Int) | unlockQ
  | wakes | comes | pop | back | again
  | gives | looksQueued | looksForOne | hasPlace | looksHigh | looksDesk | finds
  | waits
  -- a thread of the desks
  | needed | firstNeeded | look | cut | first | takes (else_ : I) | arrives | found | list | lastPlace | lastHigh | lastDesk | lastFinds | oneComes | getsUp | sleep
deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

structure S where
  m : Mem
  todo : Array (List I)
  held : Bool := false
  /-- What lies there, each behind its lock. -/
  queue : Nat := 0
  desk : Nat := 0
  sleepers : List Nat := []
  woken : List Nat := []
  comes : List Nat := []
  begun : Nat := 0
deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

/-- `most` threads may be at work besides the maker, and `all` items are to be begun. -/
def step (f : Form) (most : Int) (all : Nat) (s : S) (t : Nat) : List S := Id.run do
  let i :: rest := s.todo[t]! | return []
  let s := { s with todo := s.todo.set! t rest }
  let does (l : List I) (s : S) : S := { s with todo := s.todo.modify t (l ++ ·) }
  let if_ (b : Bool) : List I := if b then [.fence] else []
  let place (v : Int) : Bool := v.fdiv 100 < most
  let one (v : Int) : Bool := place v && v % 100 == 0
  -- `try_update`: it goes by any value that it may read if that says no, and changes the newest
  let comes (yes : List I) : List S :=
    let no := (s.m.reads t PLACES .seqCst).filterMap fun (v, m) => if one v then none else some { s with m }
    let (was, m) := s.m.rmw t PLACES (· + 101) .seqCst
    no ++ if one was then [does yes { s with m }] else []
  match i with
  | .fence => return [{ s with m := s.m.fence t }]
  | .place by_ => return [{ s with m := (s.m.rmw t PLACES (· + by_) .seqCst).2 }]
  | .puts => return [{ s with desk := s.desk + 1, m := s.m.with_ t DL }]
  | .counted => return [{ s with m := (s.m.rmw t DESK (· + 1)).2 }]
  | .lockQ => return if s.held then [] else [{ s with held := true, m := s.m.lock t QL }]
  | .unlockQ => return [{ s with held := false, m := s.m.unlock t QL }]
  | .counts => return [does (if_ f.puts) { s with queue := s.queue + 1, m := (s.m.rmw t QUEUED (· + 1)).2 }]
  | .roomThere =>
    if s.queue == 0 then return [does [.sets 0] s]
    return (s.m.reads t ROOM .relaxed).map fun (v, m) => does [.sets (if v > 0 then 1 else 0)] { s with m }
  | .sets v => return [{ s with m := s.m.write t HIGH v }]
  | .wakes => return [does (if_ f.wakes ++ [.comes]) s]
  | .comes => return comes [.pop]
  | .pop => match s.sleepers with
    | u :: l => return [{ s with sleepers := l, woken := (u :: s.woken).mergeSort, m := (s.m.with_ t SL).unlock t (3 + u) }]
    | [] => return [does ([.back] ++ if_ f.back ++ [.again]) { s with m := s.m.with_ t SL }]
  | .back => return [{ s with m := (s.m.rmw t PLACES (· - 101) .seqCst).2 }]
  | .again => return [does (if s.sleepers.isEmpty then [] else [.wakes]) { s with m := s.m.with_ t SL }]
  | .gives => return [does (if_ f.gives ++ [.looksQueued]) { s with m := (s.m.rmw t ROOM (· + 1)).2 }]
  | .looksQueued => return (s.m.reads t QUEUED .acquire).map fun (v, m) => does ((if v > 0 then [.lockQ, .roomThere, .unlockQ] else []) ++ [.looksForOne]) { s with m }
  | .looksForOne => return [does (if_ f.looks ++ [.hasPlace]) s]
  | .hasPlace => return (s.m.reads t PLACES .seqCst).map fun (v, m) => does (if place v then [.looksHigh] else []) { s with m }
  | .looksHigh => return (s.m.reads t HIGH .acquire).map fun (v, m) => does (if v > 0 then [.wakes] else [.looksDesk]) { s with m }
  | .looksDesk => return (s.m.reads t DESK .acquire).map fun (v, m) => does (if v > 0 then [.finds] else []) { s with m }
  | .finds => return [does (if s.desk > 0 then [.wakes] else []) { s with m := s.m.with_ t DL }]
  | .waits => return if s.begun ≥ all then [s] else []
  -- (what needs a thread comes before help: whoever sees by `HIGHEST` that there's any looks there first, with the lock, and goes on to the desks if he gets none)
  | .needed => return (s.m.reads t HIGH .acquire).map fun (v, m) => does (if v > 0 then [.lockQ, .firstNeeded] else [.look]) { s with m }
  | .firstNeeded =>
    if s.queue == 0 then return [does [.roomThere, .unlockQ, .look] s]
    return (s.m.reads t ROOM .relaxed).map fun (v, m) => does (if v > 0 then [.takes .firstNeeded] else [.roomThere, .unlockQ, .look]) { s with m }
  | .look => return (s.m.reads t DESK .relaxed).map fun (v, m) => does (if v > 0 then [.cut] else [.lockQ, .first]) { s with m }
  | .cut =>
    let s := { s with m := s.m.with_ t DL }
    return [if s.desk > 0 then does [.found] { s with desk := s.desk - 1 } else does [.lockQ, .first] s]
  | .first =>
    if s.queue == 0 then return [does [.roomThere, .unlockQ, .list] s]
    return (s.m.reads t ROOM .relaxed).map fun (v, m) => does (if v > 0 then [.takes .first] else [.roomThere, .unlockQ, .list]) { s with m }
  | .takes else_ =>
    let no := (s.m.reads t ROOM .relaxed).filterMap fun (v, m) => if v > 0 then none else some (does [else_] { s with m })
    let (was, m) := s.m.rmw t ROOM (· - 1)
    if was ≤ 0 then return no
    return no ++ [does [.roomThere, .unlockQ, .found] { s with m := (m.rmw t QUEUED (· - 1)).2, queue := s.queue - 1 }]
  -- (it stays at that from here on, once it has said that it's there and has woken the next one)
  | .found => return [does [.arrives, .looksForOne] { s with begun := s.begun + 1 }]
  | .arrives => return if s.comes.contains t then [does (if_ f.arrives) { s with comes := s.comes.erase t, m := (s.m.rmw t PLACES (· - 1) .seqCst).2 }] else [s]
  | .list => return [does ([.place (-100), .arrives] ++ if_ f.lies ++ [.lastPlace, .sleep]) { s with sleepers := t :: s.sleepers, m := s.m.with_ t SL }]
  | .lastPlace => return (s.m.reads t PLACES .seqCst).map fun (v, m) => does (if place v then [.lastHigh] else []) { s with m }
  | .lastHigh => return (s.m.reads t HIGH .acquire).map fun (v, m) => does (if v > 0 then [.oneComes] else [.lastDesk]) { s with m }
  | .lastDesk => return (s.m.reads t DESK .acquire).map fun (v, m) => does (if v > 0 then [.lastFinds] else []) { s with m }
  | .lastFinds => return [does (if s.desk > 0 then [.oneComes] else []) { s with m := s.m.with_ t DL }]
  | .oneComes => return comes [.getsUp]
  | .getsUp =>
    let m := s.m.with_ t SL
    if s.sleepers.contains t then return [{ s with m := m.unlock t (3 + t), sleepers := s.sleepers.erase t, woken := (t :: s.woken).mergeSort }]
    return [{ s with m := (m.rmw t PLACES (· - 101) .seqCst).2 }]
  | .sleep => return if s.woken.contains t then [does [.needed] { s with woken := s.woken.erase t, comes := (t :: s.comes).mergeSort, m := s.m.lock t (3 + t) }] else []

def clean (s : S) : S := { s with m := s.m.clean fun t => !(s.todo[t]!).isEmpty }

structure Prog where
  name : String
  most : Int
  all : Nat
  start : S

/-- One step of one of the threads. (Nothing's asked of what happens once all have begun.) -/
def nexts (f : Form) (p : Prog) (s : S) : List S :=
  if s.begun ≥ p.all then [] else (List.range s.todo.size).flatMap fun t => (step f p.most p.all s t).map clean

/-- Nobody goes on, and not all is begun. -/
def hangs (f : Form) (p : Prog) (s : S) : Bool := s.begun < p.all && (nexts f p s).isEmpty

def onDesk : List I := [.puts, .counted, .wakes]
def inQueue : List I := [.lockQ, .counts, .roomThere, .unlockQ, .wakes]
/-- `ths`: each thread's program; `asleep`: which sleep; the word with the places; and the run's room. -/
def begins (ths : List (List I)) (asleep : List Nat) (places room : Int) : S :=
  { m := .new [places, room, 0, 0, 0] ths.length (3 + ths.length), todo := ths.toArray, sleepers := asleep }

def many : Int := 1000
def programs : List Prog := [
  { name := "one hands in a piece, and one lies down", most := 1, all := 1, start := begins [onDesk ++ [.waits], [.needed]] [] 100 many },
  { name := "one hands in a later, and one lies down", most := 1, all := 1, start := begins [inQueue ++ [.waits], [.needed]] [] 100 many },
  { name := "one hands in a piece, and the last place is given back", most := 1, all := 1, start := begins [onDesk ++ [.waits], [.place (-100), .looksForOne], [.sleep]] [2] 100 many },
  { name := "one hands in a later, and the last place is given back", most := 1, all := 1, start := begins [inQueue ++ [.waits], [.place (-100), .looksForOne], [.sleep]] [2] 100 many },
  { name := "one hands in two pieces, and two sleep", most := 2, all := 2, start := begins [onDesk ++ onDesk ++ [.waits], [.sleep], [.sleep]] [1, 2] 0 many },
  { name := "one hands in a piece and a later, and two sleep", most := 2, all := 2, start := begins [onDesk ++ inQueue ++ [.waits], [.sleep], [.sleep]] [1, 2] 0 many },
  { name := "nobody sleeps yet as somebody is woken", most := 1, all := 1, start := begins [onDesk ++ [.waits], [.lockQ, .first]] [] 100 many },
  { name := "-j 1: a task of the run hands in a later, and its thread rests", most := 0, all := 1, start := begins [[.place (-100), .gives, .waits], inQueue, [.sleep]] [2] 0 0 },
  { name := "the same, and another run gives a place back", most := 0, all := 1, start := begins [[.place (-100), .gives, .waits], inQueue, [.sleep], [.place (-100), .looksForOne]] [2] 100 0 }]

/-- With each fence left out: where it is, whether it's needed, and the form. -/
def without : List (String × Bool × Form) := [
  ("`wakes`, before the word", true, { wakes := false }), ("`Sleeper::lies_down`", true, { lies := false }), ("`looks_for_one`", true, { looks := false }), ("`Queue::puts`", true, { puts := false }),
  ("`Run::has_more_room`", true, { gives := false }), ("`wakes`, once the number is taken back", false, { back := false }), ("`arrives`", false, { arrives := false }),
  ("these last two", false, { back := false, arrives := false })]

end Fences

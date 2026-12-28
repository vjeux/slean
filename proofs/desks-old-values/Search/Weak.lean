import Search.Closed
/-! # What a thread may read, by Rust's rules

Each location has its writes in one order, and a thread that only reads one may get any that isn't older than what it has to have seen (its view). A write carries its thread's view (all are `Release` at
least here), and who reads it by `Acquire` gets that; by `Relaxed` he gets it at his next fence. A read-modify-write reads the newest. All `SeqCst` operations and fences come one after the other: whoever
makes a fence has seen all that lay before those before it, and what `SeqCst` operations wrote or read; and a `SeqCst` read sees that of its own location (C++20, [atomics.order] 4.1 to 4.4).

Not here: that a thread reads what's written only because of what it does afterwards ("load buffering"), which the rules allow with `Relaxed`. Whoever uses this has to look for that himself. -/
namespace Weak

abbrev View := Array Nat
def join (a b : View) : View := Array.zipWith max a b

inductive Ord where | relaxed | acquire | seqCst
deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

structure Msg where
  val : Int
  view : View
deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

structure Mem where
  locs : Array (Array Msg)
  /-- Each thread's view, and what `Relaxed` reads have brought for its next fence. -/
  cur : Array View
  later : Array View
  /-- What all `SeqCst` operations and fences have seen so far. -/
  sc : View
  /-- What whoever had each lock last had seen. -/
  locks : Array View
deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def Mem.new (vals : List Int) (threads locks : Nat) : Mem :=
  let zero : View := .replicate vals.length 0
  { locs := (vals.map fun v => #[{ val := v, view := zero }]).toArray, cur := .replicate threads zero, later := .replicate threads zero, sc := zero, locks := .replicate locks zero }

namespace Mem
@[inline] def sees (m : Mem) (t : Nat) (v : View) : Mem := { m with cur := m.cur.modify t (join v), later := m.later.modify t (join v) }
@[inline] def isAt (m : Mem) (t l i : Nat) (o : Ord) : Mem :=
  let at_ (v : View) := v.modify l (max i)
  { m with cur := m.cur.modify t at_, later := m.later.modify t at_, sc := if o == .seqCst then at_ m.sc else m.sc }

/-- All that a read can give. -/
def reads (m : Mem) (t l : Nat) (o : Ord) : List (Int × Mem) :=
  let all := m.locs[l]!
  let from_ := max (m.cur[t]!)[l]! (if o == .seqCst then m.sc[l]! else 0)
  (List.range (all.size - from_)).map fun k =>
    let i := from_ + k
    let msg := all[i]!
    let m := m.isAt t l i o
    (msg.val, if o == .relaxed then { m with later := m.later.modify t (join msg.view) } else m.sees t msg.view)

/-- A read-modify-write, `AcqRel` or `SeqCst`: what was there. -/
def rmw (m : Mem) (t l : Nat) (f : Int → Int) (o : Ord := .acquire) : Int × Mem :=
  let i := m.locs[l]!.size
  let was := (m.locs[l]!)[i - 1]!
  let m := (m.sees t was.view).isAt t l i o
  (was.val, { m with locs := m.locs.modify l (·.push { val := f was.val, view := m.cur[t]! }) })

/-- `Release`. (All writes of one location are in one order by a lock, or by who writes there alone: so a new one is the newest.) -/
def write (m : Mem) (t l : Nat) (v : Int) (o : Ord := .acquire) : Mem :=
  let m := m.isAt t l m.locs[l]!.size o
  { m with locs := m.locs.modify l (·.push { val := v, view := m.cur[t]! }) }

def fence (m : Mem) (t : Nat) : Mem :=
  let v := join m.sc (join m.cur[t]! m.later[t]!)
  { m with sc := v, cur := m.cur.set! t v, later := m.later.set! t v }

def lock (m : Mem) (t k : Nat) : Mem := m.sees t m.locks[k]!
def unlock (m : Mem) (t k : Nat) : Mem := { m with locks := m.locks.set! k m.cur[t]! }
/-- One step with a lock held, in which nothing is read or written that others see without it. -/
def with_ (m : Mem) (t k : Nat) : Mem := (m.lock t k).unlock t k

/-- Without what nobody can read any more, so that states are the same which only differ in that. -/
def clean (m : Mem) (lives : Nat → Bool) : Mem :=
  let alive := (List.range m.cur.size).filter lives
  let least : View := (Array.range m.locs.size).map fun l => alive.foldl (fun n t => min n (m.cur[t]!)[l]!) (m.locs[l]!.size - 1)
  if least.all (· == 0) && alive.length == m.cur.size then m else
  let less (v : View) : View := Array.zipWith (· - ·) v least
  let own (a : Array View) : Array View := a.mapIdx fun t v => if lives t then less v else .replicate least.size 0
  { locs := m.locs.mapIdx fun l all => (all.extract least[l]! all.size).map fun x => { x with view := less x.view }
    cur := own m.cur, later := own m.later, sc := less m.sc, locks := m.locks.map less }
end Mem

/-! ## Small programs whose answers are known -/

inductive Do where | writes (l : Nat) (o : Ord) | adds (l : Nat) (o : Ord) | reads (l : Nat) (o : Ord) | fence
deriving Repr, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

structure Small where
  m : Mem
  todo : Array (List Do)
  got : Array (List Int)
deriving BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def Small.new (ps : List (List Do)) : Small := { m := .new [0, 0] ps.length 0, todo := ps.toArray, got := .replicate ps.length [] }

/-- One step of one of the threads. -/
def Small.nexts (s : Small) : List Small :=
  (List.range s.todo.size).flatMap fun t => match s.todo[t]! with
    | [] => []
    | i :: rest =>
      let s := { s with todo := s.todo.set! t rest }
      match i with
      | .writes l o => [{ s with m := s.m.write t l 1 o }]
      | .adds l o => [{ s with m := (s.m.rmw t l (· + 1) o).2 }]
      | .fence => [{ s with m := s.m.fence t }]
      | .reads l o => (s.m.reads t l o).map fun (v, m) => { s with m, got := s.got.modify t (v :: ·) }

/-- All threads are through, and have read this. -/
def Small.hasRead (what : List (List Int)) (s : Small) : Bool := s.todo.all (·.isEmpty) && s.got.toList.map List.reverse == what

open Do _root_.Weak.Ord in
/-- What it is, whether it's possible, the threads' programs, and what each reads. -/
def known : List (String × Bool × List (List Do) × List (List Int)) := [
  ("each writes and reads the other's, both old", true, [[writes 0 acquire, reads 1 acquire], [writes 1 acquire, reads 0 acquire]], [[0], [0]]),
  ("the same with read-modify-writes, `AcqRel`", true, [[adds 0 acquire, reads 1 acquire], [adds 1 acquire, reads 0 acquire]], [[0], [0]]),
  ("the same with a fence in each", false, [[writes 0 acquire, fence, reads 1 relaxed], [writes 1 acquire, fence, reads 0 relaxed]], [[0], [0]]),
  ("the same with a fence in one alone", true, [[writes 0 acquire, fence, reads 1 relaxed], [writes 1 acquire, reads 0 relaxed]], [[0], [0]]),
  ("the same with all four `SeqCst`", false, [[adds 0 seqCst, reads 1 seqCst], [adds 1 seqCst, reads 0 seqCst]], [[0], [0]]),
  ("one read `Relaxed`, the others `SeqCst`", true, [[adds 0 seqCst, reads 1 seqCst], [adds 1 seqCst, reads 0 relaxed]], [[0], [0]]),
  ("one with two `SeqCst`, the other with a fence", false, [[writes 0 seqCst, reads 1 seqCst], [writes 1 acquire, fence, reads 0 relaxed]], [[0], [0]]),
  ("one writes `SeqCst` and reads `Acquire`, the other with a fence", true, [[writes 0 seqCst, reads 1 acquire], [writes 1 acquire, fence, reads 0 relaxed]], [[0], [0]]),
  ("a word, then a flag: the flag and an old word, by `Acquire`", false, [[writes 0 acquire, writes 1 acquire], [reads 1 acquire, reads 0 relaxed]], [[], [1, 0]]),
  ("the same by `Relaxed`", true, [[writes 0 acquire, writes 1 acquire], [reads 1 relaxed, reads 0 relaxed]], [[], [1, 0]]),
  ("the same by `Relaxed` and a fence", false, [[writes 0 acquire, writes 1 acquire], [reads 1 relaxed, fence, reads 0 relaxed]], [[], [1, 0]]),
  ("two who see two writes in two orders, by `Acquire`", true, [[writes 0 acquire], [writes 1 acquire], [reads 0 acquire, reads 1 acquire], [reads 1 acquire, reads 0 acquire]], [[], [], [1, 0], [1, 0]]),
  ("the same with fences", false, [[writes 0 acquire], [writes 1 acquire], [reads 0 acquire, fence, reads 1 acquire], [reads 1 acquire, fence, reads 0 acquire]], [[], [], [1, 0], [1, 0]]),
  ("the same, all `SeqCst`", false, [[writes 0 seqCst], [writes 1 seqCst], [reads 0 seqCst, reads 1 seqCst], [reads 1 seqCst, reads 0 seqCst]], [[], [], [1, 0], [1, 0]]),
  ("one location, read twice: back to the old one", false, [[writes 0 acquire], [reads 0 relaxed, reads 0 relaxed]], [[], [1, 0]])]

/-- Whether the search gives the known answer: that it can be, by a way there; or that it can't, by all states that there are. -/
def isRight : String × Bool × List (List Do) × List (List Int) → Bool
  | (_, true, ps, what) => Search.sometimes Small.nexts (.new ps) (Small.hasRead what)
  | (_, false, ps, what) => Search.never Small.nexts (.new ps) (Small.hasRead what)

end Weak

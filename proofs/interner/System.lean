import Functions

/-! # Any number of threads at the interner

One step is one access to what the threads share. All of it is written by whoever holds the lock, so the writes have one order;
`now` counts them, and each has its time. A thread knows of the writes up to its `bound`: what it wrote itself, and what was
written before anything it has read (each store of an entry, of `table` and of a `OnceLock`'s value is a release store, each load
an acquire one), or before the lock was let go that it took. Of a write that is later than its bound a thread may see the old
value, for as long as you like, and of two places it may see the later write and not the earlier one. -/

namespace Interner

variable {N : Type}

/-- What the threads share. -/
structure Mem (N : Type) where
  now : Nat := 0
  /-- `names`: the name of an id, and when it was written. -/
  cell : Nat → Option (N × Nat) := fun _ => none
  /-- `tables`: when a table was made. -/
  tab : Nat → Option Nat := fun _ => none
  slot : Nat → Nat → UInt64 := fun _ _ => 0
  slotT : Nat → Nat → Nat := fun _ _ => 0
  /-- `table`, and when each number was stored there. -/
  cur : Nat := 0
  curT : Nat → Nat := fun _ => 0
  /-- `len`, under the lock. -/
  len : Nat := 0
  /-- Not in the code, which nothing here asks: how many names whoever added them is done with, and the time of the last write for
  each. -/
  ins : Nat := 0
  ready : Nat → Nat := fun _ => 0

/-- What is looked for: by a hash, and what a name is asked (`find`). -/
structure Ask (N : Type) where
  h : UInt64
  is : N → Bool

/-- Who calls `find`: `interned` or `interned_as`; or `intern`, before it takes the lock and with it. -/
inductive Call (N : Type) where
  | interned (a : Ask N)
  | intern (n : N) (locked : Bool)

/-- What a thread does next. -/
inductive Pc (N : Type) where
  | idle
  /-- `find`: loads `table`, gets that table, loads its `i`-th slot, and reads the name of an entry's id. -/
  | load (c : Call N)
  | get (c : Call N) (k : Nat)
  | probe (c : Call N) (k i : Nat)
  | check (c : Call N) (k i id : Nat)
  /-- `intern`: takes the lock (and looks again), writes the name, counts it, makes a table where it needs one, writes the entry,
  stores `table` if that one is new, and lets the lock go. -/
  | lock (n : N)
  | cell (n : N)
  | count (n : N) (id : Nat)
  | room (n : N) (id : Nat)
  | put (n : N) (id k : Nat) (grows : Bool)
  | store (n : N) (id k : Nat)
  | unlock (n : N) (id : Nat)
  /-- One of its `expect`s failed. -/
  | panicked

structure Thread (N : Type) where
  pc : Pc N := .idle
  bound : Nat := 0
  /-- Not in the code: `bound` when its last `find` began. -/
  start : Nat := 0

/-- What has been answered, and up to where the thread knew then (`b`): `intern` gave `n` the id; `find`, which began when the
thread knew of all up to `s`, answered `r`. -/
inductive Answer (N : Type) where
  | gave (n : N) (id b : Nat)
  | found (a : Ask N) (s b : Nat) (r : Option Nat)

structure Sys (N : Type) where
  mem : Mem N := {}
  holder : Option Nat := none
  /-- What the thread that let the lock go last knew. -/
  lockB : Nat := 0
  thr : Nat → Thread N := fun _ => {}
  log : List (Answer N) := []

def Call.ask [DecidableEq N] (hash : N → UInt64) : Call N → Ask N
  | .interned a => a
  | .intern n _ => ⟨hash n, fun m => decide (m = n)⟩

/-- Thread `t` is as `T` says from now on. -/
def Sys.at (S : Sys N) (t : Nat) (T : Thread N) : Sys N := { S with thr := upd S.thr t T }

/-- `find` has answered `r` to thread `t`'s call `c`: the thread goes on, its bound being `b`. -/
def Sys.answer (S : Sys N) (t b : Nat) (r : Option Nat) : Call N → Sys N
  | .interned a => { S.at t { pc := .idle, bound := b, start := (S.thr t).start } with log := .found a (S.thr t).start b r :: S.log }
  | .intern n locked => match r, locked with
    | some id, false => { S.at t { pc := .idle, bound := b, start := (S.thr t).start } with log := .gave n id b :: S.log }
    | some id, true => S.at t { pc := .unlock n id, bound := b, start := (S.thr t).start }
    | none, false => S.at t { pc := .lock n, bound := b, start := (S.thr t).start }
    | none, true => S.at t { pc := .cell n, bound := b, start := (S.thr t).start }

/-- The memory after one more write, `M` being the one with it. -/
def Mem.tick (M : Mem N) : Mem N := { M with now := M.now + 1 }

/-- `*len as usize > 1 << (at + 10)`: the last table is half full. -/
def Mem.grows (M : Mem N) : Bool := decide (M.len > 1 <<< (M.cur + 10))

/-- The table that an entry goes to: `at + usize::from(grows)`. -/
def Mem.room (M : Mem N) : Nat := M.cur + M.grows.toNat

/-- One step of thread `t`. -/
inductive Step [DecidableEq N] (hash : N → UInt64) (S : Sys N) (t : Nat) : Sys N → Prop
  /-- It calls `interned`, `interned_as` or `intern`. -/
  | call {c} : (S.thr t).pc = .idle → (∀ n, c ≠ .intern n true) →
      Step hash S t (S.at t { pc := .load c, bound := (S.thr t).bound, start := (S.thr t).bound })
  /-- It learns, by whatever way, all that thread `u` knows. -/
  | hear {u} : (S.thr t).pc = .idle →
      Step hash S t (S.at t { S.thr t with bound := max (S.thr t).bound (S.thr u).bound })
  /-- `table` is `k` to it: no later store that it is bound to see. -/
  | load {c k} : (S.thr t).pc = .load c → k ≤ S.mem.cur → (∀ j, k < j → j ≤ S.mem.cur → (S.thr t).bound < S.mem.curT j) →
      Step hash S t (S.at t { pc := .get c k, bound := max (S.thr t).bound (S.mem.curT k), start := (S.thr t).start })
  | noTable {c k} : (S.thr t).pc = .get c k → (∀ s, S.mem.tab k = some s → (S.thr t).bound < s) →
      Step hash S t (S.answer t (S.thr t).bound none c)
  | table {c k s} : (S.thr t).pc = .get c k → S.mem.tab k = some s →
      Step hash S t (S.at t { pc := .probe c k 0, bound := max (S.thr t).bound s, start := (S.thr t).start })
  /-- It has looked at all slots. -/
  | allSlots {c k i} : (S.thr t).pc = .probe c k i → size k ≤ i → Step hash S t (S.answer t (S.thr t).bound none c)
  /-- The slot is free, or was. -/
  | freeSlot {c k i} : (S.thr t).pc = .probe c k i → i < size k →
      (S.mem.slot k (place k (c.ask hash).h i) = 0 ∨ (S.thr t).bound < S.mem.slotT k (place k (c.ask hash).h i)) →
      Step hash S t (S.answer t (S.thr t).bound none c)
  | otherHash {c k i} : (S.thr t).pc = .probe c k i → i < size k → S.mem.slot k (place k (c.ask hash).h i) ≠ 0 →
      hi (S.mem.slot k (place k (c.ask hash).h i)) ≠ hi (c.ask hash).h →
      Step hash S t (S.at t { pc := .probe c k (i + 1),
                              bound := max (S.thr t).bound (S.mem.slotT k (place k (c.ask hash).h i)), start := (S.thr t).start })
  | sameHash {c k i} : (S.thr t).pc = .probe c k i → i < size k → S.mem.slot k (place k (c.ask hash).h i) ≠ 0 →
      hi (S.mem.slot k (place k (c.ask hash).h i)) = hi (c.ask hash).h →
      Step hash S t (S.at t { pc := .check c k i (idOf (S.mem.slot k (place k (c.ask hash).h i))),
                              bound := max (S.thr t).bound (S.mem.slotT k (place k (c.ask hash).h i)), start := (S.thr t).start })
  /-- The id's name isn't there, or not yet to it (`expect("a function id is a name's")`). -/
  | noName {c k i id} : (S.thr t).pc = .check c k i id → (∀ m s, S.mem.cell id = some (m, s) → (S.thr t).bound < s) →
      Step hash S t (S.at t { S.thr t with pc := .panicked })
  | itsName {c k i id m s} : (S.thr t).pc = .check c k i id → S.mem.cell id = some (m, s) → (c.ask hash).is m = true →
      Step hash S t (S.answer t (max (S.thr t).bound s) (some id) c)
  | otherName {c k i id m s} : (S.thr t).pc = .check c k i id → S.mem.cell id = some (m, s) → (c.ask hash).is m = false →
      Step hash S t (S.at t { pc := .probe c k (i + 1), bound := max (S.thr t).bound s, start := (S.thr t).start })
  /-- It takes the lock, and looks again. -/
  | lock {n} : (S.thr t).pc = .lock n → S.holder = none →
      Step hash S t { S.at t { pc := .load (.intern n true), bound := max (S.thr t).bound S.lockB,
                               start := max (S.thr t).bound S.lockB } with holder := some t }
  /-- The name gets the next number: `get_or_init` writes it if nothing is there. (Fewer than 2^32 - 1 names.) -/
  | cell {n} : (S.thr t).pc = .cell n → S.mem.len + 1 < 2 ^ 32 →
      Step hash S t { S.at t { S.thr t with pc := .count n S.mem.len, bound := S.mem.now + 1 } with
        mem := { S.mem.tick with cell := upd S.mem.cell S.mem.len
                                          (some ((S.mem.cell S.mem.len).getD (n, S.mem.now + 1))) } }
  | count {n id} : (S.thr t).pc = .count n id →
      Step hash S t { S.at t { S.thr t with pc := .room n id } with mem := { S.mem with len := S.mem.len + 1 } }
  /-- The table that the entry goes to is there. -/
  | hasRoom {n id s} : (S.thr t).pc = .room n id → S.mem.tab S.mem.room = some s →
      Step hash S t (S.at t { S.thr t with
        pc := .put n id S.mem.room S.mem.grows })
  /-- It is made, and is there for others when it is whole. -/
  | makes {n id T} : (S.thr t).pc = .room n id →
      S.mem.tab S.mem.room = none →
      grown (S.mem.slot (S.mem.room - 1))
        S.mem.room = some T →
      Step hash S t { S.at t { S.thr t with
          pc := .put n id S.mem.room S.mem.grows,
          bound := S.mem.now + 1 } with
        mem := { S.mem.tick with
          tab := upd S.mem.tab S.mem.room (some (S.mem.now + 1))
          slot := upd S.mem.slot S.mem.room T
          slotT := upd S.mem.slotT S.mem.room fun _ => S.mem.now + 1 } }
  | noRoomToGrow {n id} : (S.thr t).pc = .room n id →
      S.mem.tab S.mem.room = none →
      grown (S.mem.slot (S.mem.room - 1))
        S.mem.room = none →
      Step hash S t (S.at t { S.thr t with pc := .panicked })
  /-- The entry is written: `put`, whose loads see all there is, since only this thread writes. -/
  | put {n id k p} : (S.thr t).pc = .put n id k false → free k (S.mem.slot k) (entry (hash n) id) (size k) 0 = some p →
      Step hash S t { S.at t { S.thr t with pc := .unlock n id, bound := S.mem.now + 1 } with
        mem := { S.mem.tick with
          slot := upd S.mem.slot k (upd (S.mem.slot k) p (entry (hash n) id))
          slotT := upd S.mem.slotT k (upd (S.mem.slotT k) p (S.mem.now + 1))
          ins := S.mem.ins + 1, ready := upd S.mem.ready id (S.mem.now + 1) } }
  | putNew {n id k p} : (S.thr t).pc = .put n id k true → free k (S.mem.slot k) (entry (hash n) id) (size k) 0 = some p →
      Step hash S t { S.at t { S.thr t with pc := .store n id k, bound := S.mem.now + 1 } with
        mem := { S.mem.tick with
          slot := upd S.mem.slot k (upd (S.mem.slot k) p (entry (hash n) id))
          slotT := upd S.mem.slotT k (upd (S.mem.slotT k) p (S.mem.now + 1)) } }
  | noRoom {n id k g} : (S.thr t).pc = .put n id k g → free k (S.mem.slot k) (entry (hash n) id) (size k) 0 = none →
      Step hash S t (S.at t { S.thr t with pc := .panicked })
  | store {n id k} : (S.thr t).pc = .store n id k →
      Step hash S t { S.at t { S.thr t with pc := .unlock n id, bound := S.mem.now + 1 } with
        mem := { S.mem.tick with
          cur := k, curT := upd S.mem.curT k (S.mem.now + 1)
          ins := S.mem.ins + 1, ready := upd S.mem.ready id (S.mem.now + 1) } }
  | unlock {n id} : (S.thr t).pc = .unlock n id →
      Step hash S t { S.at t { S.thr t with pc := .idle } with
        holder := none, lockB := (S.thr t).bound, log := .gave n id (S.thr t).bound :: S.log }

/-- What any threads get to, in any order, from an empty interner. -/
inductive Reach [DecidableEq N] (hash : N → UInt64) : Sys N → Prop
  | init : Reach hash {}
  | step {S S' t} : Reach hash S → Step hash S t S' → Reach hash S'

end Interner

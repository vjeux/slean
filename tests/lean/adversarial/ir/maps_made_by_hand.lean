/-
Maps made by hand, whose fields contradict each other (spec 002 FR36): `Std.HashMap.Raw`'s size is any
number, a node of a `Std.TreeMap.Raw` says any size, its keys are in any order, and an equality, a hash
or an order is any function. `native_decide` runs slean's own code on them, and what it computes must be
what Lean's definitions say. (Trees whose balancing panics are left out: the panic prints a backtrace.)
-/
import Std.Data.DHashMap.Raw
import Std.Data.HashMap.Raw
import Std.Data.HashSet.Raw
import Std.Data.DTreeMap.Raw
import Std.Data.HashMap
import Std.Data.TreeMap
open Std

/-- `f` of the numbers around the edges of words. -/
def edges [Repr α] (what : String) (f : Nat → α) : IO Unit := do
  let es := [0, 1, 2] ++ [31, 32, 62, 63, 64, 65, 128].flatMap fun e => [2 ^ e - 1, 2 ^ e, 2 ^ e + 1]
  IO.println s!"{what}: {repr (es.map f)}"

-- Raw maps made by hand, their size field any number.
def dh (size : Nat) (buckets : Nat := 4) : DHashMap.Raw Nat (fun _ => Nat) :=
  ⟨size, ((Array.replicate buckets .nil).set! 0 (.cons 0 7 .nil))⟩
def pairs (m : DHashMap.Raw Nat (fun _ => Nat)) : List (Nat × Nat) :=
  m.fold (fun l k v => (k, v) :: l) []
def shown (m : DHashMap.Raw Nat (fun _ => Nat)) := (m.size, m.isEmpty, m.buckets.size, pairs m)

@[noinline, nospecialize] def ins [BEq α] [Hashable α] (m : DHashMap.Raw α (fun _ => β)) (a : α) (b : β) := m.insert a b
@[noinline, nospecialize] def insNew [BEq α] [Hashable α] (m : DHashMap.Raw α (fun _ => β)) (a : α) (b : β) := m.insertIfNew a b
@[noinline, nospecialize] def era [BEq α] [Hashable α] (m : DHashMap.Raw α (fun _ => β)) (a : α) := m.erase a
@[noinline, nospecialize] def tins [Ord α] (m : DTreeMap.Raw α (fun _ => β)) (a : α) (b : β) := m.insert a b
@[noinline, nospecialize] def tera [Ord α] (m : DTreeMap.Raw α (fun _ => β)) (a : α) := m.erase a
@[noinline, nospecialize] def fil (m : DHashMap.Raw α (fun _ => β)) (p : α → β → Bool) := m.filter p

def hashMaps : IO Unit := do
  edges "shown" fun e => shown (dh e)
  edges "insert" fun e => shown ((dh e).insert 5 50)
  edges "insert again" fun e => shown ((dh e).insert 0 50)
  edges "insertIfNew" fun e => shown ((dh e).insertIfNew 5 50)
  edges "insertIfNew again" fun e => shown ((dh e).insertIfNew 0 50)
  edges "erase" fun e => shown ((dh e).erase 0)
  edges "erase none" fun e => shown ((dh e).erase 9)
  edges "filter" fun e => shown ((dh e).filter fun k _ => k > 0)
  edges "map" fun e => shown ((dh e).map fun _ v => v + 1)
  edges "generic insert" fun e => shown (ins (dh e) 5 50)
  edges "generic insertIfNew" fun e => shown (insNew (dh e) 5 50)
  edges "generic erase" fun e => shown (era (dh e) 0)
  edges "generic filter" fun e => shown (fil (dh e) fun k _ => k > 0)
  edges "alter" fun e => shown ((dh e).alter 5 fun _ => some 1)
  edges "alter away" fun e => shown ((dh e).alter 0 fun _ => none)
  edges "contains" fun e => ((dh e).contains 0, (dh e).get? 0, (dh e).contains 3)
  edges "insertMany" fun e => shown ((dh e).insertMany [⟨3, 4⟩, ⟨5, 6⟩, ⟨7, 8⟩, ⟨9, 10⟩])

-- Raw trees made by hand, a node's size any number.
abbrev T := DTreeMap.Internal.Impl Nat (fun _ => Nat)
def node (size k : Nat) (l r : T := .leaf) : T := .inner size k (10 * k) l r
partial def show' : T → String
  | .leaf => "."
  | .inner s k _ l r => s!"({show' l} {k}:{s} {show' r})"
def raw (t : T) : DTreeMap.Raw Nat (fun _ => Nat) := ⟨t⟩

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)
def sizes : Array Nat := #[1, 2, 3, 5, 9, 2 ^ 31, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 65, 2 ^ 128]
/-- A tree of keys from `lo` to `hi`, often of another size than it says. -/
partial def gen (s : UInt64) (lo hi depth : Nat) : T × UInt64 := Id.run do
  let s := next s
  if hi ≤ lo || depth == 0 || s % 7 == 0 then return (.leaf, s)
  let k := lo + (next s).toNat % (hi - lo)
  let (l, s) := gen (next (next s)) lo k (depth - 1)
  let (r, s) := gen (next s) (k + 1) hi (depth - 1)
  let s := next s
  let size := if s % 3 == 0 then
      if l matches .leaf || r matches .leaf then 1 + (next s).toNat % 3 else sizes[(next s).toNat % sizes.size]!
    else 1 + l.size + r.size
  return (.inner size k (10 * k) l r, next s)
/-- Rounds in which Lean finds a tree that is not balanced. -/
def unbalanced : List Nat := [22, 59, 106]
def randomTrees (rounds : Nat) : IO Unit := do
  let mut s : UInt64 := 88172645463325252
  for i in [0:rounds] do
    let (t, s') := gen s 0 16 5
    s := next s'
    let k := s.toNat % 17
    if unbalanced.contains i then continue
    let m := raw t
    IO.println s!"{i} {k} {show' t}\n  erase {show' (m.erase k).inner}\n  insert {show' (m.insert k 7).inner}\n  filter {show' (m.filter fun k _ => k % 3 != 1).inner}\n  generic {show' (tins m k 7).inner} {show' (tera m k).inner}\n  read {m.size} {m.isEmpty} {m.contains k} {m.keys}"


-- An order, an equality and a hash that are none.
structure K where
  n : Nat
instance : Ord K := ⟨fun a b => match (a.n * 7 + b.n * 5 + a.n * b.n) % 3 with | 0 => .lt | 1 => .eq | _ => .gt⟩
instance : BEq K := ⟨fun a b => (a.n * 3 + b.n) % 4 == 0⟩
instance : Hashable K := ⟨fun a => (a.n % 5).toUInt64⟩
def lies : IO Unit := do
  for i in [0:40] do
    let ks := ((List.range 12).map fun j => (i * 7 + j * j * 5) % 23).map K.mk
    let k : K := ⟨i % 23⟩
    let t : TreeMap.Raw K Nat := ks.foldl (fun t k => t.insert k k.n) ∅
    let h : HashMap.Raw K Nat := ks.foldl (fun t k => t.insert k k.n) ∅
    let g := (ks.toArray.groupByKey fun k => (⟨k.n % 6⟩ : K)).fold (fun l k ks => (k.n, ks.map (·.n)) :: l) []
    IO.println s!"{i} tree {t.keys.map (·.n)} {(t.erase k).keys.map (·.n)} {t.get? k} {t.size}"
    IO.println s!"  hash {h.keys.map (·.n)} {(h.erase k).keys.map (·.n)} {h.get? k} {h.size} groups {g}"

def main : IO Unit := do
  hashMaps
  randomTrees 150
  lies
#eval main

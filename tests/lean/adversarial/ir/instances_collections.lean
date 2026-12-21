import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.TreeSet
/-!
Adversarial IR test (spec 006 FR16, spec 015 FR2): instances the compiler must not assume lawful, and
collections built on them. Comparisons, hashes and numerals come from instances: a reversed order,
an order with ties, an equality that is not equality, a hash that sends every key to one bucket, a
numeral instance that is another number, a `Decidable` instance computed by hand. A hash map keyed
by any of them, tree maps in custom orders and sorts must follow the instance, and each collection
must agree with a list doing the same operations one by one.
-/
open Std

/-! Orders and equalities. -/

structure Rev where
  n : Nat
  deriving Repr, Inhabited
instance : Ord Rev := ⟨fun a b => compare b.n a.n⟩
instance : LT Rev := ⟨fun a b => b.n < a.n⟩
instance (a b : Rev) : Decidable (a < b) := inferInstanceAs (Decidable (b.n < a.n))
instance : BEq Rev := ⟨fun a b => a.n == b.n⟩
instance : Hashable Rev := ⟨fun _ => 0⟩
/-- Equal when equal mod 10, hashed so: a lawful equality that is not `=`. -/
structure Mod10 where
  n : Nat
  deriving Repr, Inhabited
instance : BEq Mod10 := ⟨fun a b => a.n % 10 == b.n % 10⟩
instance : Hashable Mod10 := ⟨fun a => hash (a.n % 10)⟩
instance : Ord Mod10 := ⟨fun a b => compare (a.n % 10) (b.n % 10)⟩
/-- Never equal, not even to itself. -/
structure Never where
  n : Nat
  deriving Repr
instance : BEq Never := ⟨fun _ _ => false⟩
instance : Hashable Never := ⟨fun a => hash a.n⟩

@[noinline] def lessCount [LT α] [DecidableRel (α := α) (· < ·)] (x : α) (xs : List α) : Nat := xs.countP (· < x)
@[noinline] def maxBy [Ord α] (xs : List α) (d : α) : α := xs.foldl (fun a b => if (compare a b).isLT then b else a) d
@[noinline] def dedup [BEq α] (xs : List α) : List α := xs.foldl (fun out x => if out.contains x then out else out ++ [x]) []

/-! Numerals and arithmetic from instances. -/

structure Sat where
  v : UInt8
  deriving Repr, BEq
instance (n : Nat) : OfNat Sat n := ⟨⟨if n > 200 then 200 else n.toUInt8⟩⟩
instance : Add Sat := ⟨fun a b => ⟨if a.v.toNat + b.v.toNat > 200 then 200 else a.v + b.v⟩⟩
instance : HAdd Sat Nat Nat := ⟨fun a b => a.v.toNat + b⟩
instance : Neg Sat := ⟨fun a => ⟨200 - a.v⟩⟩
@[noinline] def satSum (xs : List Sat) : Sat := xs.foldl (· + ·) 0
@[noinline] def satMix (x : Sat) : List Sat × Nat := ([x + 5, -x, -(-x + 1), (300 : Sat)], x + (7 : Nat))

/-! `Decidable` computed by hand, and propositions decided through several routes. -/

def Even' (n : Nat) : Prop := ∃ k, n = 2 * k
instance (n : Nat) : Decidable (Even' n) :=
  if h : n % 2 = 0 then .isTrue ⟨n / 2, by omega⟩ else .isFalse fun ⟨k, hk⟩ => h (by omega)
@[noinline] def decided (n : Nat) : List Bool :=
  [decide (Even' n), if Even' n ∧ n > 3 then true else false, decide (¬ Even' n ∨ n = 4), decide (n = 3 → Even' n),
   decide (∀ m, m < n → m * m < 20), decide (∃ m, m < n ∧ m * m = 16)]

/-! Maps against a list doing the same. -/

inductive Op where | ins (k v : Nat) | del (k : Nat) | alt (k : Nat) | clear
  deriving Repr
@[noinline] def script (n : Nat) : List Op := (List.range n).map fun i =>
  let k := (i * 7 + i / 5) % 23
  if i % 11 == 10 then .clear else if i % 4 == 3 then .del k else if i % 5 == 2 then .alt k else .ins k i
def applyList [BEq κ] (key : Nat → κ) (l : List (κ × Nat)) : Op → List (κ × Nat)
  | .ins k v => (key k, v) :: l.filter (fun p => !(p.1 == key k))
  | .del k => l.filter (fun p => !(p.1 == key k))
  | .alt k => match l.find? (·.1 == key k) with
    | some (_, v) => if v % 2 == 0 then (key k, v + 1) :: l.filter (fun p => !(p.1 == key k)) else l.filter (fun p => !(p.1 == key k))
    | none => (key k, 1000) :: l
  | .clear => l.drop (l.length / 2 + l.length)
@[noinline] def hashRun [BEq κ] [Hashable κ] [EquivBEq κ] [LawfulHashable κ] (key : Nat → κ) (ops : List Op) : List Bool := Id.run do
  let mut m : HashMap κ Nat := ∅
  let mut l : List (κ × Nat) := []
  let mut out := []
  for op in ops do
    m := match op with
      | .ins k v => m.insert (key k) v
      | .del k => m.erase (key k)
      | .alt k => m.alter (key k) fun | some v => if v % 2 == 0 then some (v + 1) else none | none => some 1000
      | .clear => ∅
    l := applyList key l op
    out := (m.size == l.length && (List.range 25).all fun k => m[key k]? == (l.find? (·.1 == key k)).map (·.2)) :: out
  return out
@[noinline] def treeRun (cmp : κ → κ → Ordering) [TransCmp cmp] (key : Nat → κ) (ops : List Op) : List Nat × Nat := Id.run do
  let mut m : TreeMap κ Nat cmp := ∅
  for op in ops do
    m := match op with
      | .ins k v => m.insert (key k) v
      | .del k => m.erase (key k)
      | .alt k => m.alter (key k) fun | some v => some (v * 2) | none => none
      | .clear => m
  return (m.toList.map (·.2), m.foldl (fun h _ v => (h * 31 + v) % 1000003) 7)

/-! Sorting by keys with ties, by a reversed order, and binary search in a sorted array. -/

@[noinline] def sorts (xs : Array (Nat × Char)) : List (Array (Nat × Char)) :=
  [xs.insertionSort (fun a b => a.1 < b.1), xs.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)),
   xs.insertionSort (fun a b => a.2 > b.2), (xs.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray, (xs.toList.mergeSort (fun a b => b.1 ≤ a.1)).toArray]

def main : IO Unit := do
  let rs := [3, 1, 4, 1, 5, 9, 2, 6].map Rev.mk
  IO.println s!"{lessCount (Rev.mk 4) rs} {(maxBy rs ⟨7⟩).n} {(dedup rs).length} {rs.contains ⟨9⟩} {lessCount 4 [3, 1, 4, 1, 5, 9, 2, 6]}"
  let ms := [13, 3, 24, 7, 17, 4].map Mod10.mk
  IO.println s!"{(dedup ms).map (·.n)} {(maxBy ms ⟨0⟩).n} {ms.contains ⟨103⟩} {([Never.mk 1, Never.mk 1]).contains ⟨1⟩} {(dedup [Never.mk 1, Never.mk 1]).length}"
  IO.println s!"{repr (satSum [100, 50, 40, 30])} {repr (satSum [])} {repr (satMix 10)} {repr (satMix 250)} {(5 : Sat) == 5} {(300 : Sat) == 201}"
  for n in [0, 3, 4, 5, 6] do IO.println s!"{decided n}"
  let ops := script 200
  IO.println s!"{(hashRun (κ := Nat) id ops).all id} {(hashRun (κ := Nat) id ops).length} {(hashRun (κ := String) toString ops).all id} {(hashRun (κ := UInt8 × Bool) (fun k => (k.toUInt8, k % 2 == 0)) ops).all id}"
  IO.println s!"{treeRun (κ := Nat) compare id ops}"
  IO.println s!"{treeRun (κ := Nat) (fun a b => compare b a) id ops}"
  IO.println s!"{treeRun (κ := String) compare toString ops} {(TreeSet.ofList [3, 1, 2, 3] compare).toList} {(HashSet.ofList [1, 2, 2]).size}"
  let xs := #[(3, 'a'), (1, 'b'), (3, 'c'), (2, 'd'), (1, 'e'), (3, 'b'), (0, 'z')]
  for s in sorts xs do IO.println s!"{s}"
  IO.println s!"{(#[1, 3, 5, 7, 9].binSearch 7 (· < ·))} {(#[1, 3, 5].binSearch 4 (· < ·))} {((Array.range 100).map (· * 37 % 101)).qsort (· < ·) == (Array.range 101).filter fun i => i != 101 * 0 + 64}"
  let big : HashMap Nat Nat := (List.range 3000).foldl (fun m i => m.insert (i * i % 5003) i) ∅
  IO.println s!"{big.size} {(List.range 5003).foldl (fun h k => (h * 31 + big.getD k 7) % 1000003) 1} {(big.filter fun k _ => k % 2 == 0).size}"

#eval main

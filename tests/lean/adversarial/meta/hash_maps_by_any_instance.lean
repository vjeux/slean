import Lean
/-!
`Std.HashMap`, `Std.HashSet`, their buckets and `Array.groupByKey`, with a hash that puts all keys into one bucket, an equality
that is none, and instances that note each time they are asked. What the maps hold, in which bucket and order, and what was asked
in which order are Lean's (spec 002 FR36, FR40).

It's the library's own functions that are asked, each by its name. A call written out would run a copy, which the compiler makes
for the types and instances given, `nospecialize` or not.
-/
open Lean Std

abbrev Map := DHashMap.Raw Nat fun _ => Nat
abbrev Units := DHashMap.Raw Nat fun _ => Unit
abbrev Groups := DHashMap.Raw Nat fun _ => Array Nat
abbrev Bucket := DHashMap.Internal.AssocList Nat fun _ => Nat

-- `Unit` for each type that is erased
abbrev OfMap (τ : Type) := Unit → Unit → BEq Nat → Hashable Nat → τ
abbrev OfSet (τ : Type) := Unit → BEq Nat → Hashable Nat → τ
abbrev OfBucket (τ : Type) := Unit → Unit → τ

structure Library where
  empty : OfMap (Nat → Map)
  insert : OfMap (Map → Nat → Nat → Map)
  get? : OfMap (Map → Nat → Option Nat)
  get! : OfMap (Inhabited Nat → Map → Nat → Nat)
  size : OfMap (Map → Nat)
  isEmpty : OfMap (Map → Bool)
  toList : OfMap (Map → List (Nat × Nat))
  keys : OfMap (Map → List Nat)
  toArray : OfMap (Map → Array (Nat × Nat))
  filter : OfMap ((Nat → Nat → Bool) → Map → Map)
  ofList : OfMap (List (Nat × Nat) → Map)
  alter : OfMap (Map → Nat → (Option Nat → Option Nat) → Map)
  erase : OfMap (Map → Nat → Map)
  groupByKey : OfMap ((Nat → Nat) → Array Nat → Groups)
  rawInsert : OfMap (Map → Nat → Nat → Map)
  rawInsertIfNew : OfMap (Map → Nat → Nat → Map)
  rawContains : OfMap (Map → Nat → Bool)
  rawGet? : OfMap (Map → Nat → Option Nat)
  rawFilter : OfBucket ((Nat → Nat → Bool) → Map → Map)
  expandGo : OfBucket (Hashable Nat → Nat → Array Bucket → Array Bucket → Array Bucket)
  capacity : Nat → Nat
  bucketGet? : OfBucket (BEq Nat → Nat → Bucket → Option Nat)
  bucketGetD : OfBucket (BEq Nat → Nat → Nat → Bucket → Nat)
  bucketContains : OfBucket (BEq Nat → Nat → Bucket → Bool)
  bucketLength : OfBucket (Bucket → Nat)
  bucketFilter : OfBucket ((Nat → Nat → Bool) → Bucket → Bucket → Bucket)
  setEmpty : OfSet (Nat → Units)
  setInsert : OfSet (Units → Nat → Units)
  setContains : OfSet (Units → Nat → Bool)
  setGet? : OfSet (Units → Nat → Option Nat)
  setToList : OfSet (Units → List Nat)
  setToArray : OfSet (Units → Array Nat)
  setFold : OfSet (Unit → (Nat → Nat → Nat) → Nat → Units → Nat)
  setFilter : OfSet ((Nat → Bool) → Units → Units)
  setOfArray : OfSet (Array Nat → Units)

unsafe def the {α : Type} (f : Name) (module : Name := .anonymous) : CoreM α := do
  let f := if module.isAnonymous then f else mkPrivateNameCore module f
  ofExcept ((← getEnv).evalConst α {} f)

unsafe def library : CoreM Library := do
  let defs := `Std.Data.DHashMap.Internal.Defs
  return {
    empty := ← the ``HashMap.emptyWithCapacity, insert := ← the ``HashMap.insert, get? := ← the ``HashMap.get?
    get! := ← the ``HashMap.get!, size := ← the ``HashMap.size, isEmpty := ← the ``HashMap.isEmpty
    toList := ← the ``HashMap.toList, keys := ← the ``HashMap.keys, toArray := ← the ``HashMap.toArray
    filter := ← the ``HashMap.filter, ofList := ← the ``HashMap.ofList, alter := ← the ``HashMap.alter
    erase := ← the ``HashMap.erase, groupByKey := ← the ``Array.groupByKey
    rawInsert := ← the ``DHashMap.Internal.Raw₀.insert, rawInsertIfNew := ← the ``DHashMap.Internal.Raw₀.insertIfNew
    rawContains := ← the ``DHashMap.Internal.Raw₀.contains, rawGet? := ← the ``DHashMap.Internal.Raw₀.Const.get?
    rawFilter := ← the ``DHashMap.Internal.Raw₀.filter
    expandGo := ← the `Std.DHashMap.Internal.Raw₀.expand.go defs, capacity := ← the `Std.DHashMap.Internal.numBucketsForCapacity defs
    bucketGet? := ← the ``DHashMap.Internal.AssocList.get?, bucketGetD := ← the ``DHashMap.Internal.AssocList.getD
    bucketContains := ← the ``DHashMap.Internal.AssocList.contains, bucketLength := ← the ``DHashMap.Internal.AssocList.length
    bucketFilter := ← the `Std.DHashMap.Internal.AssocList.filter.go `Std.Data.DHashMap.Internal.AssocList.Basic
    setEmpty := ← the ``HashSet.emptyWithCapacity, setInsert := ← the ``HashSet.insert, setContains := ← the ``HashSet.contains
    setGet? := ← the ``HashSet.get?, setToList := ← the ``HashSet.toList, setToArray := ← the ``HashSet.toArray
    setFold := ← the ``HashSet.fold, setFilter := ← the ``HashSet.filter, setOfArray := ← the ``HashSet.ofArray }

/-- What the instances were asked. -/
abbrev Log := IO.Ref (Array String)
unsafe def noted {α : Type} (log : Log) (what : String) (v : α) : α :=
  unsafeBaseIO do
    log.modify (·.push what)
    return v
/-- The keys' instances. (In a structure, or every `==` of the test itself would ask them.) -/
structure Keys where
  e : BEq Nat
  h : Hashable Nat
unsafe def keys (log : Log) (hash : Nat → UInt64) (beq : Nat → Nat → Bool) : Keys :=
  { e := ⟨fun a b => noted log s!"{a}={b}" (beq a b)⟩, h := ⟨fun k => noted log s!"h{k}" (hash k)⟩ }
def asked (log : Log) : IO String := do
  let a ← log.swap #[]
  return s!"{a.size} asked, {hash a.toList}" ++ if a.size ≤ 12 then s!" {a}" else ""

/-- What lies where. -/
def lies {β : Type} [ToString β] (m : DHashMap.Raw Nat fun _ => β) : String :=
  let buckets := m.buckets.map fun b => b.toList.map fun ⟨k, v⟩ => s!"{k}:{v}"
  let some_ := (buckets.zipIdx.filter (!·.1.isEmpty)).map fun (b, i) => s!"{i}{b}"
  s!"{m.size} in {buckets.size} " ++ if some_.size ≤ 5 then s!"{some_}" else s!"{hash some_.toList}"

unsafe def each (lib : Library) (name : String) (hash : Nat → UInt64) (beq : Nat → Nat → Bool) : CoreM Unit := do
  let log ← IO.mkRef #[]
  let ks := keys log hash beq
  let say (what : String) (r : String) : IO Unit := do IO.println s!"{what}: {r}; {← asked log}"
  IO.println s!"## {name}"
  let mut m := lib.empty () () ks.e ks.h 8
  for k in [0:30] do m := lib.insert () () ks.e ks.h m (k * 7 % 31) k
  say "insert" (lies m)
  let kept := m
  for k in [0:12] do m := lib.rawInsertIfNew () () ks.e ks.h m (k * 5) (100 + k)
  say "if new" (lies m)
  for k in [0:12] do m := lib.rawInsert () () ks.e ks.h m (k * 3) (200 + k)
  say "again" (lies m)
  let probe := [0, 3, 14, 30, 31, 1000]
  say "found" s!"{probe.map (lib.get? () () ks.e ks.h m ·)} {probe.map (lib.rawGet? () () ks.e ks.h m ·)} {probe.map (lib.rawContains () () ks.e ks.h m ·)}"
  for k in probe do
    if (lib.get? () () ks.e ks.h m k).isSome then say "get!" s!"{lib.get! () () ks.e ks.h ⟨9⟩ m k}"
  for k in probe do m := lib.erase () () ks.e ks.h m k
  for k in probe do m := lib.alter () () ks.e ks.h m k fun v => if k == 14 then none else some (v.getD 40 + 1)
  say "erased, altered" (lies m)
  say "filtered" s!"{lies (lib.filter () () ks.e ks.h (fun k v => (k + v) % 3 != 0) m)} {lies (lib.rawFilter () () (fun k _ => k % 2 == 0) m)}"
  say "listed" s!"{lib.size () () ks.e ks.h m} {lib.isEmpty () () ks.e ks.h m} {lib.isEmpty () () ks.e ks.h (lib.empty () () ks.e ks.h 0)} {lib.toList () () ks.e ks.h m} {lib.keys () () ks.e ks.h m} {lib.toArray () () ks.e ks.h m}"
  say "from a list" (lies (lib.ofList () () ks.e ks.h (kept.buckets.toList.flatMap (·.toList.map fun ⟨k, v⟩ => (k, v)))))
  say "groups" (lies (lib.groupByKey () () ks.e ks.h (· % 5) (Array.range 40)))
  let b := m.buckets.foldl (fun (a : Bucket) b => if b.toList.length > a.toList.length then b else a) .nil
  say "a bucket" s!"{lib.bucketLength () () b} {probe.map (lib.bucketGet? () () ks.e · b)} {probe.map (lib.bucketGetD () () ks.e · 5 b)} {probe.map (lib.bucketContains () () ks.e · b)} {(lib.bucketFilter () () (fun k _ => k % 2 == 1) .nil b).toList.map (·.1)}"
  let more := lib.expandGo () () ks.h 1 kept.buckets (Array.replicate (2 * kept.buckets.size) .nil)
  say "expanded" (lies ⟨kept.size, more⟩)
  let mut s := lib.setOfArray () ks.e ks.h #[5, 5, 2, 8, 11]
  for k in [0:14] do s := lib.setInsert () ks.e ks.h s (k * 3)
  say "a set" (lies s)
  say "of it" s!"{probe.map (lib.setGet? () ks.e ks.h s ·)} {probe.map (lib.setContains () ks.e ks.h s ·)} {lib.setToList () ks.e ks.h s} {lib.setToArray () ks.e ks.h s} {lib.setFold () ks.e ks.h () (fun a k => a * 3 + k) 1 s} {lies (lib.setFilter () ks.e ks.h (· % 2 == 0) s)} {lies (lib.setInsert () ks.e ks.h (lib.setEmpty () ks.e ks.h 100) 7)}"
  -- what others hold is as it was
  IO.println s!"kept: {lies kept}"

/-- `n` maps, 60 random operations on each, by random instances: a digest of all that came out and was asked. -/
unsafe def random (lib : Library) (n : Nat) : CoreM Unit := do
  let state ← IO.mkRef (88172645463325252 : UInt64)
  let next (n : Nat) : IO Nat := do
    let mut x ← state.get
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    state.set x
    return x.toNat % n
  let mut d : UInt64 := 7
  for i in [0:n] do
    let bits := (← next (2 ^ 60)) * 2 ^ 60 + (← next (2 ^ 60))
    let beq : Nat → Nat → Bool := match ← next 5 with
      | 0 => fun a b => (hash (a * 24 + b)).toNat % 7 == 0 || a == b
      | 1 => fun a b => bits.testBit ((a * 11 + b) % 120)
      | 2 => fun a b => a % 5 == b % 5
      | _ => fun a b => a == b
    let spread : Nat → UInt64 := match ← next 4 with
      | 0 => fun k => hash (k + bits)
      | 1 => fun k => (k * 2 ^ 33).toUInt64
      | 2 => fun k => (k % 3).toUInt64
      | _ => fun k => k.toUInt64
    let log ← IO.mkRef #[]
    let ks := keys log spread beq
    let mut m := lib.empty () () ks.e ks.h (← next 20)
    let mut other := m
    for _ in [0:60] do
      let (op, k, v) := (← next 14, ← next 40, ← next 1000)
      let mut said := 0
      match op with
      | 0 | 1 | 2 => m := lib.insert () () ks.e ks.h m k v
      | 3 => m := lib.rawInsert () () ks.e ks.h m k v
      | 4 | 5 => m := lib.rawInsertIfNew () () ks.e ks.h m k v
      | 6 | 7 => m := lib.erase () () ks.e ks.h m k
      | 8 | 9 => m := lib.alter () () ks.e ks.h m k fun o => if v % 3 == 0 then none else some (o.getD 1 * 2 + v)
      | 10 => m := lib.filter () () ks.e ks.h (fun a b => (a * 31 + b + v) % 5 != 0) m
      | 11 => other := m; said := (lib.get? () () ks.e ks.h m k).getD 8888 + (lib.rawContains () () ks.e ks.h m k).toNat
      | 12 => m := lib.ofList () () ks.e ks.h ((lib.toList () () ks.e ks.h m).take 9 ++ (lib.toList () () ks.e ks.h other).take 9)
      | _ => said := (lies (lib.groupByKey () () ks.e ks.h (· * v % 40) (Array.range (k + 1)))).hash.toNat
      d := mixHash d (hash (op, said, lies m))
    d := mixHash d (hash (((← log.get).toList), lies other))
    if i % 50 == 49 then IO.println s!"{i + 1}: {d}"

unsafe def all : CoreM Unit := do
  let lib ← library
  each lib "its own" hash (· == ·)
  each lib "one bucket" (fun _ => 77) (· == ·)
  each lib "the upper half only" (fun k => k.toUInt64 <<< 40) (· == ·)
  each lib "equal by thirds" (fun k => (k % 3).toUInt64) (fun a b => a % 3 == b % 3)
  each lib "less or equal" (fun _ => 0) (· ≤ ·)
  each lib "never equal" (fun k => k.toUInt64 * 0x9E3779B97F4A7C15) (fun _ _ => false)
  each lib "always equal" (fun k => k.toUInt64) (fun _ _ => true)
  IO.println s!"{[0, 1, 2, 3, 8, 12, 13, 1000, 2 ^ 64, 2 ^ 70 + 1].map lib.capacity}"
  random lib 400

run_meta all

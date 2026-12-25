import Lean
/-! Stock Lean's side of `containers_stock.rs`: `lean --run containers_stock.lean <container> [line]`
does the operations of one test and prints, for each text it checks, the text's hash on a line of its
own, or only the text of the line asked for. -/
open Lean

abbrev Out := ReaderT (Option Nat) (StateT Nat IO)
def put (text : String) : Out Unit := do
  let n ← getModify (· + 1)
  match ← read with
  | none => (← IO.getStdout).putStrLn (toString text.hash)
  | some line => if n == line then (← IO.getStdout).putStrLn text

def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

def keys (seed n a b c d : Nat) : Array Name := Id.run do
  let mut out := #[]
  let mut x := seed
  for i in [0:n] do
    x := lcg x
    out := out.push <| match x % 4 with
      | 0 => Name.mkSimple s!"k{x % a}"
      | 1 => Name.mkNum `n (x % b)
      | 2 => (`a).str s!"s{x % c}" |>.str "t"
      | _ => Name.mkNum (Name.mkSimple s!"m{i % 7}") (x % d)
  return out

def erased (i : Nat) : Bool := i % 2 == 0 || i % 7 == 3

partial def treeShape : Std.DTreeMap.Internal.Impl Name (fun _ => Nat) → String
  | .leaf => "."
  | .inner sz k v l r => s!"({sz} {k}={v} {treeShape l} {treeShape r})"

def treeMap : Out Unit := do
  let shape (m : NameMap Nat) := treeShape m.inner.inner
  for seed in [0:200] do
    let ks := keys seed (seed % 120 + 1) 97 50 31 5
    let mut m : NameMap Nat := {}
    for h : i in [0:ks.size] do
      m := m.insert ks[i] i
      put (shape m)
    put (toString (ks.map (m.find? ·)))
    for h : i in [0:ks.size] do
      if erased i then
        m := m.erase ks[i]
        put (shape m)

open Std.DTreeMap.Internal (Impl)
open Std.DTreeMap.Internal.Impl in
partial def anyShape : Impl Nat (fun _ => Nat) → String
  | .leaf => "."
  | .inner sz k v l r => s!"({sz} {k}={v} {anyShape l} {anyShape r})"

/-- A tree in no order, its sizes any numbers: small ones, right ones, large ones and ones past a machine word. -/
def anyTree : Nat → StateM Nat (Impl Nat (fun _ => Nat))
  | 0 => return .leaf
  | d + 1 => do
    let x ← modifyGet fun x => (lcg x, lcg x)
    if x / 16 % 5 == 0 then return .leaf
    let l ← anyTree d
    let r ← anyTree d
    let y ← modifyGet fun x => (lcg x, lcg x)
    let sz := match y / 16 % 6 with
      | 0 => y / 64 % 9
      | 1 => 2 ^ 63 + y / 64 % 3 - 1
      | 2 => 2 ^ 64 + y / 64 % 5
      | 3 => (2 ^ 63 - 1) / 3 + y / 64 % 3
      | _ => 1 + l.size + r.size
    return .inner sz (y / 256 % 12) d l r

/-- Lean's own operations, those with the `!`, on trees that aren't maps: what `native_decide` can ask. -/
def anyTrees : Out Unit := do
  for seed in [0:3000] do
    let (t, x) := (anyTree 5).run seed
    let k := x / 16 % 12
    put (anyShape (t.insert! k 77))
    put (anyShape (t.erase! k))
    put (anyShape (t.filter! fun k' v => (k' + v + x / 1024) % 3 != 0))

partial def rbShape : RBNode Name (fun _ => Nat) → String
  | .leaf => "."
  | .node c l k v r => s!"({if c matches .red then "R" else "B"} {k}={v} {rbShape l} {rbShape r})"

set_option linter.deprecated false in
def rbMap : Out Unit := do
  for seed in [0:200] do
    let ks := keys seed (seed % 120 + 1) 97 50 31 5
    let mut m : RBMap Name Nat Name.quickCmp := {}
    for h : i in [0:ks.size] do
      m := m.insert ks[i] i
      put (rbShape m.val)
    put (toString (ks.map (m.find? ·)))
    for h : i in [0:ks.size] do
      if erased i then
        m := m.erase ks[i]
        put (rbShape m.val)

def bucketShape : Std.DHashMap.Internal.AssocList Name (fun _ => Nat) → String
  | .nil => ""
  | .cons k v t => s!"{k}={v} " ++ bucketShape t

def hashShape (m : Std.HashMap Name Nat) : String :=
  let r := m.inner.inner
  s!"{r.size}/{r.buckets.size}: " ++ "|".intercalate (r.buckets.toList.map bucketShape)

def hashMap : Out Unit := do
  for seed in [0:200] do
    let ks := keys seed (seed % 150 + 1) 97 50 31 5
    let mut m : Std.HashMap Name Nat := {}
    for h : i in [0:ks.size] do
      m := m.insert ks[i] i
      put (hashShape m)
    put (toString (ks.map (m.get? ·)))

partial def trieShape : PersistentHashMap.Node Name Nat → String
  | .entries es => "[" ++ ",".intercalate (es.toList.map fun
      | .entry k v => s!"{k}={v}"
      | .ref n => trieShape n
      | .null => "_") ++ "]"
  | .collision ks vs _ => s!"C{ks.toList}{vs.toList}"

def persistentHashMap : Out Unit := do
  for seed in [0:150] do
    let ks := keys seed (seed * 7 % 400 + 1) 997 500 331 50
    let mut m : PersistentHashMap Name Nat := {}
    for h : i in [0:ks.size] do
      m := m.insert ks[i] i
      if i % 13 == 0 || i + 1 == ks.size then
        put (trieShape m.root)
    put (toString (ks.map (m.find? ·)))
    for h : i in [0:ks.size] do
      if i % 3 == 0 then
        m := m.erase ks[i]
    put (trieShape m.root)
    -- `alter`: removals, updates, no-ops and insertions of absent keys
    for h : i in [0:ks.size] do
      m := m.alter ks[i] fun o => match i % 4 with
        | 0 => none
        | 1 => some (o.getD 0 + 1000)
        | 2 => o
        | _ => match o with | none => some i | some _ => none
      if i % 7 == 0 || i + 1 == ks.size then
        put (trieShape m.root)

def sMap : Out Unit := do
  for seed in [0:100] do
    let ks := keys seed (seed * 3 % 200 + 2) 199 99 61 9
    let mut m : SMap Name Nat := {}
    for h : i in [0:ks.size] do
      if i == ks.size / 2 then
        m := m.switch
      m := m.insert ks[i] i
    put s!"{m.stage₁} {hashShape m.map₁} {trieShape m.map₂.root}"
    let asked := ks ++ keys (seed + 1000) 20 199 99 61 9
    put s!"{asked.map (m.find? ·)} {asked.map (m.find?' ·)} {asked.map (m.contains ·)}"

partial def nodeShape : PersistentArrayNode Nat → String
  | .node cs => "N[" ++ ",".intercalate (cs.toList.map nodeShape) ++ "]"
  | .leaf vs => s!"L{vs.toList}"

def persistentArray : Out Unit := do
  -- The whole trie of a large array only where a step can change it, its tail and numbers always.
  let shape (t : PersistentArray Nat) :=
    let trie := if t.size < 2000 || (t.size + 1) % 32 < 3 then nodeShape t.root else ""
    s!"{trie} T{t.tail.toList} {t.size} {t.shift} {t.tailOff}"
  for n in [1, 31, 32, 33, 64, 100, 1023, 1024, 1025, 1100, 33000, 33900] do
    let mut t : PersistentArray Nat := {}
    for i in [0:n] do
      t := t.push (i * 7)
      if i < 2000 || i % 997 == 0 then put (shape t)
    for i in [0:n] do
      if i % 5 == 0 then
        t := t.set i (i + 1)
    put s!"{nodeShape t.root} T{t.tail.toList}"
    put (toString ((List.range (n + 2)).map fun i => if i < t.size then some (t.get! i) else none))
    for i in [0:n] do
      t := t.pop
      if i < 2000 || i % 997 == 0 then put (shape t)

def main (args : List String) : IO Unit := do
  let test := match args[0]! with
    | "tree map" => treeMap
    | "trees of any size" => anyTrees
    | "red-black map" => rbMap
    | "hash map" => hashMap
    | "persistent hash map" => persistentHashMap
    | "staged map" => sMap
    | _ => persistentArray
  discard <| (test.run (args[1]?.map (·.toNat!))).run 0

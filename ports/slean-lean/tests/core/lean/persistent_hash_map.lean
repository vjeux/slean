import Lean
/-!
Differential test of slean-core's `Lean.PersistentHashMap` twin against Lean's compiled code:
insertions and erasures of the same key sequences through `PersistentHashMap.insert`/`erase` and
through the Rust twin must build the same trie (entries, collision nodes, keys and values in
order).
-/
open Lean PersistentHashMap

@[extern "l_SleanCore_namePHashMapInsert"]
opaque SleanCore.namePHashMapInsert {α : Type} : PersistentHashMap Name α → Name → α → PersistentHashMap Name α

@[extern "l_SleanCore_namePHashMapErase"]
opaque SleanCore.namePHashMapErase {α : Type} : PersistentHashMap Name α → @& Name → PersistentHashMap Name α

@[extern "l_SleanCore_namePHashMapFind"]
opaque SleanCore.namePHashMapFind {α : Type} : @& PersistentHashMap Name α → @& Name → Option α

@[extern "l_SleanCore_namePHashMapAlter"]
opaque SleanCore.namePHashMapAlter {α : Type} : PersistentHashMap Name α → Name → (Option α → Option α) → PersistentHashMap Name α

partial def nodeShape : Node Name Nat → String
  | .entries es => "[" ++ String.intercalate "," (es.toList.map fun
      | .entry k v => s!"{k}={v}"
      | .ref n => nodeShape n
      | .null => "_") ++ "]"
  | .collision ks vs _ => s!"C{ks.toList}{vs.toList}"

def shape (m : PersistentHashMap Name Nat) : String := nodeShape m.root

def keys (seed n : Nat) : Array Name := Id.run do
  let mut out := #[]
  let mut x := seed
  for i in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    let k := match x % 4 with
      | 0 => Name.mkSimple s!"k{x % 997}"
      | 1 => Name.mkNum `n (x % 500)
      | 2 => (`a).str s!"s{x % 331}" |>.str "t"
      | _ => Name.mkNum (Name.mkSimple s!"m{i % 7}") (x % 50)
    out := out.push k
  return out

def main : IO UInt32 := do
  let mut checked := 0
  let mut erased := 0
  let mut altered := 0
  let mut bad := 0
  for seed in [0:150] do
    let ks := keys seed (seed * 7 % 400 + 1)
    let mut lean : PersistentHashMap Name Nat := {}
    let mut rust : PersistentHashMap Name Nat := {}
    for h : i in [0:ks.size] do
      lean := lean.insert ks[i] i
      rust := SleanCore.namePHashMapInsert rust ks[i] i
      checked := checked + 1
      if i % 13 == 0 || i + 1 == ks.size then
        if shape lean != shape rust then
          bad := bad + 1
          if bad ≤ 3 then IO.println s!"seed {seed} step {i}: differs"
    for k in ks do
      if lean.find? k != SleanCore.namePHashMapFind rust k then
        bad := bad + 1
    for h : i in [0:ks.size] do
      if i % 3 == 0 then
        lean := lean.erase ks[i]
        rust := SleanCore.namePHashMapErase rust ks[i]
        erased := erased + 1
    if shape lean != shape rust then
      bad := bad + 1
      if bad ≤ 3 then IO.println s!"seed {seed} after erasures: differs"
    -- `alter`: removals, updates, insertions of absent keys and no-ops, through collision nodes
    -- and collapsing children.
    for h : i in [0:ks.size] do
      let f : Option Nat → Option Nat := match i % 4 with
        | 0 => fun _ => none
        | 1 => fun o => some (o.getD 0 + 1000)
        | 2 => fun o => o
        | _ => fun o => match o with | none => some i | some _ => none
      lean := lean.alter ks[i] f
      rust := SleanCore.namePHashMapAlter rust ks[i] f
      altered := altered + 1
      if i % 7 == 0 || i + 1 == ks.size then
        if shape lean != shape rust then
          bad := bad + 1
          if bad ≤ 3 then IO.println s!"seed {seed} alter {i}: differs"
  IO.println s!"persistent_hash_map: {checked} insertions, {erased} erasures, {altered} alterations, {bad} differences"
  return if bad == 0 then 0 else 1

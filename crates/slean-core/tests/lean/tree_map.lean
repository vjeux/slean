import Lean
/-!
Differential test of slean-core's `Std.TreeMap` twin against Lean's compiled code: `NameMap`
insertions of the same key sequences through `NameMap.insert` and through the Rust twin must
build trees of the same shape (sizes, keys, values node for node).
-/
open Lean Std.DTreeMap.Internal

@[extern "l_SleanCore_nameMapInsert"]
opaque SleanCore.nameMapInsert {α : Type} : NameMap α → Name → α → NameMap α

@[extern "l_SleanCore_nameMapFind"]
opaque SleanCore.nameMapFind {α : Type} : @& NameMap α → @& Name → Option α

@[extern "l_SleanCore_nameMapErase"]
opaque SleanCore.nameMapErase {α : Type} : NameMap α → @& Name → NameMap α

partial def shape : Impl Name (fun _ => Nat) → String
  | .leaf => "."
  | .inner sz k v l r => s!"({sz} {k}={v} {shape l} {shape r})"

def tree (m : NameMap Nat) : Impl Name (fun _ => Nat) := m.inner.inner

def keys (seed n : Nat) : Array Name := Id.run do
  let mut out := #[]
  let mut x := seed
  for i in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    let k := match x % 4 with
      | 0 => Name.mkSimple s!"k{x % 97}"
      | 1 => Name.mkNum `n (x % 50)
      | 2 => (`a).str s!"s{x % 31}" |>.str "t"
      | _ => Name.mkNum (Name.mkSimple s!"m{i % 7}") (x % 5)
    out := out.push k
  return out

def main : IO UInt32 := do
  let mut checked := 0
  let mut bad := 0
  let mut erased := 0
  for seed in [0:200] do
    let ks := keys seed (seed % 120 + 1)
    let mut lean : NameMap Nat := {}
    let mut rust : NameMap Nat := {}
    for h : i in [0:ks.size] do
      lean := lean.insert ks[i] i
      rust := SleanCore.nameMapInsert rust ks[i] i
      checked := checked + 1
      if shape (tree lean) != shape (tree rust) then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"seed {seed} step {i}: {shape (tree lean)} vs {shape (tree rust)}"
    for k in ks do
      if lean.find? k != SleanCore.nameMapFind rust k then
        bad := bad + 1
    -- Erase every other key (and some absent ones), comparing after each step.
    for h : i in [0:ks.size] do
      if i % 2 == 0 || i % 7 == 3 then
        lean := lean.erase ks[i]
        rust := SleanCore.nameMapErase rust ks[i]
        erased := erased + 1
        if shape (tree lean) != shape (tree rust) then
          bad := bad + 1
          if bad ≤ 3 then IO.println s!"erase seed {seed} step {i}: {shape (tree lean)} vs {shape (tree rust)}"
  IO.println s!"tree_map: {checked} insertions, {erased} erasures, {bad} differences"
  return if bad == 0 then 0 else 1

import Lean
/-!
Differential test of slean-core's `Lean.SMap` twin against Lean's compiled code: stage-1 and
stage-2 insertions (repeated keys, a key of `map₁` reinserted in stage 2), `switch`, `find?`,
`find?'` and `contains` through `SMap` and through the Rust twin.
-/
open Lean

@[extern "l_SleanCore_nameSMapInsert"]
opaque SleanCore.nameSMapInsert {α : Type} : SMap Name α → Name → α → SMap Name α
@[extern "l_SleanCore_nameSMapSwitch"]
opaque SleanCore.nameSMapSwitch {α : Type} : SMap Name α → SMap Name α
@[extern "l_SleanCore_nameSMapFind"]
opaque SleanCore.nameSMapFind {α : Type} : @& SMap Name α → @& Name → Option α
@[extern "l_SleanCore_nameSMapFindPrime"]
opaque SleanCore.nameSMapFindPrime {α : Type} : @& SMap Name α → @& Name → Option α
@[extern "l_SleanCore_nameSMapContains"]
opaque SleanCore.nameSMapContains {α : Type} : @& SMap Name α → @& Name → Bool

def shape (m : SMap Name Nat) : String :=
  s!"{m.stage₁} {m.map₁.toList} {m.map₂.toList}"

def keys (seed n : Nat) : Array Name := Id.run do
  let mut out := #[]
  let mut x := seed
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := out.push (match x % 3 with
      | 0 => Name.mkSimple s!"k{x % 199}"
      | 1 => Name.mkNum `n (x % 99)
      | _ => (`a).str s!"s{x % 61}")
  return out

def main : IO UInt32 := do
  let mut checked := 0
  let mut bad := 0
  for seed in [0:100] do
    let ks := keys seed (seed * 3 % 200 + 2)
    let half := ks.size / 2
    let mut lean : SMap Name Nat := {}
    let mut rust : SMap Name Nat := {}
    for h : i in [0:ks.size] do
      if i == half then
        lean := lean.switch
        rust := SleanCore.nameSMapSwitch rust
      lean := lean.insert ks[i] i
      rust := SleanCore.nameSMapInsert rust ks[i] i
      checked := checked + 1
    if shape lean != shape rust then
      bad := bad + 1
      if bad ≤ 3 then IO.println s!"seed {seed}: {shape lean} vs {shape rust}"
    for k in ks ++ keys (seed + 1000) 20 do
      if lean.find? k != SleanCore.nameSMapFind rust k
          || lean.find?' k != SleanCore.nameSMapFindPrime rust k
          || lean.contains k != SleanCore.nameSMapContains rust k then
        bad := bad + 1
  IO.println s!"smap: {checked} insertions, {bad} differences"
  return if bad == 0 then 0 else 1

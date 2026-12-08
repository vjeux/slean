import Lean
/-!
Differential test of slean-core's `Lean.RBMap` twin against Lean's compiled code: insertions
and erasures of the same key sequences through `RBMap` and through the Rust twin must build the
same red-black trees (colors, keys and values node for node).
-/
set_option linter.deprecated false
open Lean

abbrev M := RBMap Name Nat Name.quickCmp

@[extern "l_SleanCore_nameRBMapInsert"]
opaque SleanCore.nameRBMapInsert : M → Name → Nat → M
@[extern "l_SleanCore_nameRBMapErase"]
opaque SleanCore.nameRBMapErase : M → @& Name → M
@[extern "l_SleanCore_nameRBMapFind"]
opaque SleanCore.nameRBMapFind : @& M → @& Name → Option Nat

partial def shape : RBNode Name (fun _ => Nat) → String
  | .leaf => "."
  | .node c l k v r => s!"({if c matches .red then "R" else "B"} {k}={v} {shape l} {shape r})"

def keys (seed n : Nat) : Array Name := Id.run do
  let mut out := #[]
  let mut x := seed
  for i in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := out.push (match x % 3 with
      | 0 => Name.mkSimple s!"k{x % 97}"
      | 1 => Name.mkNum `n (x % 50)
      | _ => Name.mkNum (Name.mkSimple s!"m{i % 7}") (x % 5))
  return out

def main : IO UInt32 := do
  let mut checked := 0
  let mut erased := 0
  let mut bad := 0
  for seed in [0:200] do
    let ks := keys seed (seed % 120 + 1)
    let mut lean : M := {}
    let mut rust : M := {}
    for h : i in [0:ks.size] do
      lean := lean.insert ks[i] i
      rust := SleanCore.nameRBMapInsert rust ks[i] i
      checked := checked + 1
      if shape lean.val != shape rust.val then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"seed {seed} step {i}: differs"
    for k in ks do
      if lean.find? k != SleanCore.nameRBMapFind rust k then
        bad := bad + 1
    for h : i in [0:ks.size] do
      if i % 2 == 0 || i % 7 == 3 then
        lean := lean.erase ks[i]
        rust := SleanCore.nameRBMapErase rust ks[i]
        erased := erased + 1
        if shape lean.val != shape rust.val then
          bad := bad + 1
          if bad ≤ 3 then IO.println s!"erase seed {seed} step {i}: {shape lean.val} vs {shape rust.val}"
  IO.println s!"rbmap: {checked} insertions, {erased} erasures, {bad} differences"
  return if bad == 0 then 0 else 1

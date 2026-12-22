import Lean
/-!
Differential test of lean-containers' `Lean.PersistentArray` twin against Lean's compiled code:
pushes past several trie levels, `set` in the trie and in the tail, `pop` down through leaf and
level boundaries, and `get` through `PersistentArray` and through the Rust twin must leave the same
structure (root trie, tail, size, shift, tailOff).
-/
open Lean

@[extern "l_SleanCore_pArrayPush"]
opaque SleanCore.pArrayPush {α : Type} : PersistentArray α → α → PersistentArray α
@[extern "l_SleanCore_pArraySet"]
opaque SleanCore.pArraySet {α : Type} : PersistentArray α → Nat → α → PersistentArray α
@[extern "l_SleanCore_pArrayPop"]
opaque SleanCore.pArrayPop {α : Type} : PersistentArray α → PersistentArray α
@[extern "l_SleanCore_pArrayGet"]
opaque SleanCore.pArrayGet {α : Type} : @& PersistentArray α → @& Nat → Option α

partial def nodeShape : PersistentArrayNode Nat → String
  | .node cs => "N[" ++ String.intercalate "," (cs.toList.map nodeShape) ++ "]"
  | .leaf vs => s!"L{vs.toList}"

def shape (t : PersistentArray Nat) : String :=
  s!"{nodeShape t.root} T{t.tail.toList} {t.size} {t.shift} {t.tailOff}"

def main : IO UInt32 := do
  let mut bad := 0
  let mut ops := 0
  for n in [1, 31, 32, 33, 64, 100, 1023, 1024, 1025, 1100, 33000, 33900] do
    let mut lean : PersistentArray Nat := {}
    let mut rust : PersistentArray Nat := {}
    for i in [0:n] do
      lean := lean.push (i * 7)
      rust := SleanCore.pArrayPush rust (i * 7)
      ops := ops + 1
      if (i < 2000 || i % 997 == 0) && shape lean != shape rust then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"push {n} {i}: differs"
    for i in [0:n] do
      if i % 5 == 0 then
        lean := lean.set i (i + 1)
        rust := SleanCore.pArraySet rust i (i + 1)
        ops := ops + 1
    if shape lean != shape rust then
      bad := bad + 1
      if bad ≤ 3 then IO.println s!"set {n}: differs"
    for i in [0:n + 2] do
      if (if i < lean.size then some (lean.get! i) else none) != SleanCore.pArrayGet rust i then
        bad := bad + 1
    for i in [0:n] do
      lean := lean.pop
      rust := SleanCore.pArrayPop rust
      ops := ops + 1
      if (i < 2000 || i % 997 == 0) && shape lean != shape rust then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"pop {n} {i}: {shape lean} vs {shape rust}"
  IO.println s!"persistent_array: {ops} operations, {bad} differences"
  return if bad == 0 then 0 else 1

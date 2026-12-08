import Lean
/-!
Differential test of slean-core's `Std.HashMap` twin against Lean's compiled code: insertions of
the same key sequences through `Std.HashMap.insert` and through the Rust twin must give the same
size and the same buckets (bucket count, keys and values in list order).
-/
open Lean Std.DHashMap.Internal

@[extern "l_SleanCore_nameHashMapInsert"]
opaque SleanCore.nameHashMapInsert {α : Type} : Std.HashMap Name α → Name → α → Std.HashMap Name α

@[extern "l_SleanCore_nameHashMapGet"]
opaque SleanCore.nameHashMapGet {α : Type} : @& Std.HashMap Name α → @& Name → Option α

def bucketShape : AssocList Name (fun _ => Nat) → String
  | .nil => ""
  | .cons k v t => s!"{k}={v} " ++ bucketShape t

def shape (m : Std.HashMap Name Nat) : String :=
  let r := m.inner.inner
  s!"{r.size}/{r.buckets.size}: " ++ String.intercalate "|" (r.buckets.toList.map bucketShape)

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
  for seed in [0:200] do
    let ks := keys seed (seed % 150 + 1)
    let mut lean : Std.HashMap Name Nat := {}
    let mut rust : Std.HashMap Name Nat := {}
    for h : i in [0:ks.size] do
      lean := lean.insert ks[i] i
      rust := SleanCore.nameHashMapInsert rust ks[i] i
      checked := checked + 1
      if shape lean != shape rust then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"seed {seed} step {i}: {shape lean} vs {shape rust}"
    for k in ks do
      if lean.get? k != SleanCore.nameHashMapGet rust k then
        bad := bad + 1
  IO.println s!"hash_map: {checked} insertions, {bad} differences"
  return if bad == 0 then 0 else 1

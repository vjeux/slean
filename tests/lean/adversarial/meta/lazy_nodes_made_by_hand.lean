import Lean
/-! A discrimination tree's node that is `lazy` and gives another `lazy` one: no function of Lean's makes that, a program can. Lean reports it and goes on
with the default, the same for what's merged. -/
open Lean Meta DiscrTree
def l (t : Trie Nat) : Trie Nat := .lazy (.pure t)
def n1 : Trie Nat := .node #[1] #[]
def two : Trie Nat := .node #[7] #[(.star, n1), (.other, .chain .arrow n1)]
def tries : List (String × Trie Nat) := [("node", n1), ("lazy", l n1), ("lazy twice", l (l n1)), ("lazy thrice", l (l (l two))), ("lazy suffix", l (.suffix #[.star, .other] 0 5)), ("chain to a lazy twice", .chain .star (l (l n1))),
  ("suffix past its end", .suffix #[.star] 3 5), ("suffix from 2^64", .suffix #[.star, .other] (2^64) 5), ("suffix from 2^64 + 1", .suffix #[.star, .other] (2^64 + 1) 5), ("lazy in a node", .node #[2] #[(.star, l (l two)), (.other, l two)])]
def tree (t : Trie Nat) : DiscrTree Nat := { root := ({} : PersistentHashMap Key (Trie Nat)).insert (.const `a 1) t |>.insert .star t }
def say {α : Type} [ToString α] (s : String) (x : Unit → α) : IO Unit := do
  if let some w ← IO.getEnv "ONLY" then if w != s then return
  if let some f ← IO.getEnv "STEPS" then IO.FS.withFile f .append fun h => h.putStrLn s
  IO.println s!"{s}: {x ()}"
instance : ToString Key := ⟨fun k => toString (repr k)⟩
partial def showT (t : Trie Nat) : Nat → String
  | 0 => "…"
  | d + 1 => match t with
    | .chain k c => s!"chain {k} ({showT c d})" | .node vs cs => s!"node {vs} {cs.toList.map fun (k, c) => (toString k, showT c d)}" | .lazy t => s!"lazy ({showT t.get d})" | .suffix ks i v => s!"suffix {ks} {i} {v}"
def showD (t : DiscrTree Nat) : String := s!"{t.root.toList.map fun (k, c) => (toString k, showT c 5)}"
#eval show IO Unit from do
  for (what, t) in tries do
    let d := tree t
    say s!"{what}, force" fun _ => let ⟨r, _⟩ := t.force; showT r 5
    say s!"{what}, getEntriesWithKeys" fun _ => [#[.star], #[.star, .star], #[.star, .other], #[.star, .star, .star], #[.const `a 1, .star, .other], #[.star, .other, .arrow]].map (d.getEntriesWithKeys ·)
    say s!"{what}, insertKeyValue" fun _ => showD (d.insertKeyValue #[.star, .star] 9)
    say s!"{what}, foldValues" fun _ => (d.foldValues (fun s v => s ++ toString v ++ " ") "", d.values, d.size)
    say s!"{what}, fold" fun _ => d.fold (fun s ks v => s ++ s!"{ks}={v} ") ""
    say s!"{what}, toArray" fun _ => d.toArray.map fun (ks, v) => (s!"{ks}", v)
    say s!"{what}, format" fun _ => (toString (Std.format d)).replace "\n" "⏎"
    say s!"{what}, containsValueP" fun _ => (d.containsValueP (· == 7), d.containsValueP (· == 99))
    say s!"{what}, mapArrays" fun _ => showD (d.mapArrays (·.map (· + 1)))
    for (what', t') in tries do
      say s!"{what} beside {what'}, ofModuleRoots" fun _ => showD (DiscrTree.ofModuleRoots #[(tree t).root.toArray, (tree t').root.toArray])

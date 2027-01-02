import Lean
/-! The trees that an import's constants are in can be made by hand: `ConstTrie`, `ImportedTree` and `ImportedConsts` have public constructors. Lean looks for a child by halves, whatever the order of the children is, and what it then finds
or doesn't is what anybody has to find (spec 012 FR6). Each of a tree's first ten children changes its place with the next one and with the last one. -/
open Lean

def names : List Name := [`a, `b, `c, `d, `e, `f, `g, `h, `i, `j, `k]
def byHash : Array Name := names.toArray.qsort fun a b => a.hash < b.hash
def children (l : Array Name) : Array (ConstTrie Nat) := l.mapIdx fun i n => .leaf n i
def changed : List (Array Name) := byHash :: byHash.reverse :: (List.range 10).flatMap fun i => [byHash.swapIfInBounds i (i + 1), byHash.swapIfInBounds i 10]

-- a module's own tree
#eval changed.map fun l => names.map (ConstTrie.inner .anonymous (children l)).find?
#eval changed.map fun l => names.map (ConstTrie.node `x 7 (children l)).find?
-- an import's, one module's and several ones'
def trees : List (ImportedConsts Nat) := changed.flatMap fun l =>
  [{ tree := .mod 3 (.inner .anonymous (children l)) }, { tree := .merged .anonymous none ((children l).map (.mod 3 ·)) },
   { tree := .lazy .anonymous none (.mk fun _ => (children l).map (.mod 4 ·)) }]
#eval trees.map fun t => names.map t.find?
#eval trees.map fun t => names.map t.findEntry?
-- and with the table of answers before it, where each question is asked twice
def leaves (l : Array Name) : Array (ConstTrie Unit) := l.map fun n => .leaf n ()
#eval show IO Unit from do
  for l in changed do
    for tree in [ImportedTree.mod 3 (.inner .anonymous (leaves l)), .merged .anonymous none ((leaves l).map (.mod 3 ·)), .lazy .anonymous none (.mk fun _ => (leaves l).map (.mod 4 ·))] do
      let t ← ImportedConsts.withCache { tree }
      let found := (names ++ names).map t.findExtraEntryCached?
      IO.println s!"{found.map (·.map (·.2))} {found == (names ++ names).map t.findEntry?} {(names.map t.findExtraModIdxCached?) == names.map fun n => (t.findEntry? n).map (·.2)}"
-- two children with one hash, one of them not beside the other
#eval
  let two : List Name := [.num .anonymous (2 ^ 64), .num .anonymous (2 ^ 64 + 1)]
  let l := byHash.push two[0]! |>.push two[1]!
  (List.range 11).map fun i => let l := l.swapIfInBounds i 11; (two ++ names).map (ConstTrie.inner .anonymous (children l)).find?

import Lean
/-!
spec 036 FR5, Lean v4.37.0: the constants of an import are found in prefix trees (`Lean/ConstTrie.lean`), one for each module and one that they are
merged into when a name is first asked for. Children lie in the order of their hashes, and what tells two of one hash apart is the last part of the
name: `a.17`, `a.18446744073709551616` and every number from there on have one hash. So these are in it, as names, as prefixes of others, in one
module and in several; a name that's a constant and a prefix; one that several modules have; the same names in every order.
-/
open Lean

def big : Nat := 2 ^ 64
/-- Names by twos and threes, of parts of which many have one hash. -/
def parts : List (Name → Name) :=
  [(.str · "a"), (.str · "b"), (.num · 17), (.num · big), (.num · (big + 1)), (.num · (2 ^ 70)), (.num · 0), (.str · "17"), (.str · "")]
def names : List Name :=
  let one := parts.map (· .anonymous)
  let two := one.flatMap fun n => parts.map (· n)
  .anonymous :: one ++ two ++ ((two.take 40).flatMap fun n => (parts.take 6).map (· n))
def show_ (n : Name) : String := toString (repr n |>.pretty 1000)

-- the hashes that the test is about
#eval [17, big, big + 1, 2 ^ 70].map fun k => (Name.num `a k).hash == (Name.num `a 17).hash

/-- `names` in an order that `seed` makes. -/
def shuffled (seed : Nat) (ns : List Name) : Array Name := Id.run do
  let mut a := ns.toArray
  let mut s := seed
  for i in [0:a.size] do
    s := (s * 1103515245 + 12345) % 2 ^ 31
    a := a.swapIfInBounds i (i + s / 7 % (a.size - i))
  return a

/-- What a tree finds, as one number: for each name its value and whether it's the right one. -/
def found (find? : Name → Option Nat) (right : Name → Option Nat) (ns : List Name) : Nat × UInt64 :=
  ns.foldl (init := (0, 7)) fun (wrong, h) n => (if find? n == right n then wrong else wrong + 1, mixHash h (hash (find? n)))
def ordered (t : ConstTrie Nat) : UInt64 × Nat :=
  Id.run <| t.foldlM (m := Id) (init := (7, 0)) fun (h, k) n v => (mixHash (mixHash h (hash (show_ n))) (hash v), k + 1)
partial def shape : ConstTrie Nat → String
  | .leaf k v => s!"{show_ k}={v}"
  | .inner k cs => s!"{show_ k}[{", ".intercalate (cs.toList.map shape)}]"
  | .node k v cs => s!"{show_ k}={v}[{", ".intercalate (cs.toList.map shape)}]"

/-! ## One module's tree -/
def few : Array Name := #[.num `a 17, .num `a big, .num (.num `a 17) big, `a, .num `a (big + 1), .str (.num `a big) "c", `b.c]
#eval shape (.ofArrays few (Array.range 7))
#eval shape (.ofArrays few.reverse (Array.range 7))
#eval shape (.ofArrays #[] #[])
#eval shape (.ofArrays #[.anonymous] #[5])
-- of a name that's there twice the last counts, and what has no value isn't there
#eval shape (.ofArrays #[`a, `b, `a, `c] #[1, 2, 3])
#eval show IO Unit from do
  for seed in [1, 2, 3, 4] do
    let ns := shuffled seed names
    let t := ConstTrie.ofArrays (ns.take 300) (Array.range 300)
    let right (n : Name) : Option Nat := (ns.take 300).findIdx? (· == n)
    IO.println s!"{seed}: {found t.find? right names}, {ordered t}, {(ConstTrie.ofNames ns).foldlM (m := Id) (fun k _ _ => k + 1) 0} names"

/-! ## Several modules' -/
/-- The names of module `i` of `k`: each name in one to three of them. -/
def moduleOf (seed k i : Nat) : Array Name :=
  (shuffled (seed + i) names).filter fun n => let h := (hash (show_ n)).toNat; h % k == i || (h / 64) % k == i || (h / 4096) % (3 * k) == i
def trees (seed k : Nat) : Array (Nat × ConstTrie Nat) :=
  (Array.range k).map fun i => let ns := moduleOf seed k i; (i, .ofArrays ns (ns.map fun n => 1000 * i + (hash (show_ n)).toNat % 1000))
/-- The first module that has `n`, with its value there. -/
def firstOf (ts : Array (Nat × ConstTrie Nat)) (n : Name) : Option (Nat × Nat) :=
  ts.findSome? fun (i, t) => (t.find? n).map (·, i)
#eval show IO Unit from do
  for (seed, k) in [(1, 1), (2, 2), (3, 3), (4, 7), (5, 40)] do
    let ts := trees seed k
    let t := ImportedConsts.mergeModuleTreesLazy ts
    let cached ← ImportedConsts.withCache t
    let wrong := names.filter fun n => t.findEntry? n != firstOf ts n || t.find? n != (firstOf ts n).map (·.1) || cached.findEntry? n != firstOf ts n
    let entries := Id.run <| t.foldlEntriesM (m := Id) (init := (7 : UInt64)) fun h n e => mixHash (mixHash h (hash (show_ n))) (hash e)
    IO.println s!"{k} modules: {t.size} names, {wrong.length} wrong, all {entries}"
    -- the last one that has it, and none where two have it
    let last := ImportedConsts.mergeModuleTreesLazy ts (·.back?)
    let none' := ImportedConsts.mergeModuleTreesLazy ts fun _ => none
    let dups := ImportedConsts.collectDuplicates ts
    let isDup (n : Name) := (ts.filter fun (_, t) => (t.find? n).isSome).size > 1
    IO.println s!"  the last: {(names.filter fun n => last.findEntry? n != firstOf ts.reverse n).length} wrong; no answer for two: {
      (names.filter fun n => (none'.findEntry? n).isSome != ((firstOf ts n).isSome && !isDup n)).length} wrong"
    IO.println s!"  in several: {dups.size}, {(names.filter isDup).length}, {dups.foldl (fun h d => mixHash (mixHash h (hash (show_ d.name))) (hash d.entries)) (7 : UInt64)}"
    IO.println s!"  but for those of one import: {
      (ImportedConsts.collectDuplicates ts ((Array.range k).map fun i => if i % 3 == 0 then 1 else if i % 3 == 1 then 2 else 0)).size}, all of one: {
      (ImportedConsts.collectDuplicates ts ((Array.range k).map fun _ => 1)).size}"
    -- an entry changed, where several modules have the name
    let changed := dups.foldl (init := t) fun t d => t.modifyAt d.name fun
      | .lazy k e? cs => .lazy k (e?.map fun (v, i) => (v + 1, i)) cs
      | .merged k e? cs => .merged k (e?.map fun (v, i) => (v + 1, i)) cs
      | t => t
    IO.println s!"  changed: {(names.filter fun n => changed.find? n != (t.find? n).map fun v => if isDup n then v + 1 else v).length} wrong, before as it was: {
      (names.filter fun n => t.findEntry? n != firstOf ts n).length} wrong"

/-! ## All of Lean's -/
run_meta do
  let env ← getEnv
  let m := env.constants.map₁
  let mut (n, wrong) := (0, 0)
  let mut h : UInt64 := 7
  for (k, c) in m do
    n := n + 1
    h := h + hash k
    unless c.name == k && (m.find? k).any (·.name == k) && (env.find? k).any (·.name == k) do wrong := wrong + 1
    -- the names beside it: with another part, and without the last
    for k' in [Name.num k 17, .num k big, .str k "", .str k "17"] do
      if (m.find? k').isSome != (env.find? k').isSome || (m.find? k').any (·.name != k') then wrong := wrong + 1
  IO.println s!"{n} constants: {h}, {wrong} wrong, {m.size}"

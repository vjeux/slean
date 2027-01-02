import Lean
import Lake
/-!
spec 012 FR45: an import's constants are found by their names in the files of its modules. Lean has a tree of them, which it merges from its modules' own (`ImportedConsts`): here every node of the two
that an environment has is gone through, by this file's own code, and each name there is asked for: what has a constant or a function of it, and in which module, and what has none. And names that begin
with these, which nobody has.
-/
open Lean

/-- Each node of a merged tree: its name, and what it has, if anything. -/
partial def nodes (f : Name → Option (α × Nat) → IO Unit) : ImportedTree α → IO Unit
  | .mod i t => ofModule i t
  | .merged k e cs => do f k e; cs.forM (nodes f)
  | .lazy k e cs => do f k e; cs.get.forM (nodes f)
where
  ofModule (i : Nat) (t : ConstTrie α) : IO Unit := do
    f t.key (t.val?.map (·, i))
    t.children.forM (ofModule i)

unsafe def sameUnsafe (a b : ConstantInfo) : Bool := ptrEq a b
/-- Whether both are one object. -/
@[implemented_by sameUnsafe] opaque same (a b : ConstantInfo) : Bool

def isSame : Option (ConstantInfo × Nat) → Option (ConstantInfo × Nat) → Bool
  | some (c, i), some (d, j) => same c d && i == j
  | none, none => true
  | _, _ => false

structure Said where
  there : Nat := 0
  notThere : Nat := 0
  wrong : Array Name := #[]

def check (env : Environment) : IO Unit := do
  let consts := env.constants.map₁
  let said ← IO.mkRef ({} : Said)
  let note (n : Name) (is right : Bool) := said.modify fun s =>
    { s with
      there := s.there + if is then 1 else 0
      notThere := s.notThere + if is then 0 else 1
      wrong := if right || s.wrong.size ≥ 10 then s.wrong else s.wrong.push n }
  let ask (n : Name) (e : Option (ConstantInfo × Nat)) : IO Unit := do
    let c := e.map (·.1)
    let one := fun (a b : Option ConstantInfo) => match a, b with
      | some a, some b => same a b
      | none, none => true
      | _, _ => false
    let right := isSame (consts.findEntry? n) e && isSame (consts.findConstEntryCached? n) e && one (consts.find? n) c && one (consts.findConstCached? n) c
      && consts.findConstModIdxCached? n == e.map (·.2) && one (env.find? n) c && one (env.constants.find? n) c && env.contains n == c.isSome
      && (e.isNone || (env.getModuleIdxFor? n).isSome)
    note n e.isSome right
    -- (nobody has these)
    let others := [.str n "no such name", .num n 4711, .str (.num n 0) "x"]
    for n in others do
      unless consts.findEntry? n |>.isSome do
        note n false ((env.find? n).isNone && !env.contains n && (consts.findConstModIdxCached? n).isNone && (env.getModuleIdxFor? n).isNone)
  nodes ask consts.tree
  let s ← said.get
  IO.println s!"{s.there} constants, {s.notThere} names without one, wrong: {s.wrong}"

/-- The same of each name again, which is asked for in another order by other objects. -/
def again (env : Environment) : IO Unit := do
  let mut all := #[]
  for (i, d) in env.header.moduleData.toList.zipIdx.map (fun (d, i) => (i, d)) do
    if i % 13 == 7 then all := all ++ d.constNames.map (i, ·)
  let mut wrong := 0
  for (i, n) in all.reverse do
    let n' := n.components.foldl (init := Name.anonymous) fun p part => match part with
      | .str _ s => .str p s
      | .num _ k => .num p k
      | .anonymous => p
    let some c := env.find? n' | wrong := wrong + 1
    let some j := env.getModuleIdxFor? n' | wrong := wrong + 1
    -- (a module before it can have the same theorem)
    unless c.name == n && (j.toNat == i || j.toNat < i && (env.header.moduleData[j]!.constNames.contains n)) do wrong := wrong + 1
  IO.println s!"{all.size} names again, wrong: {wrong}"

run_cmd do
  let env ← getEnv
  check env
  again env

module

public import Lean.Elab.Command
import all Init.Data.List.Basic
import all Lean.Environment
import Std.Data.HashMap
meta import Lean.Elab.Command
meta import Lean.Meta.Tactic.Simp
meta import all Lean.Environment
/-!
spec 012 FR45: as `names_of_an_import.lean`, for a file of the module system: what it sees of a module depends on how it imports it, and there's a second tree, of what it shows others, and a third one, of the
names that the modules' code has besides their constants.
-/
open Lean

/-- Each node of a merged tree: its name, and what it has, if anything. -/
meta partial def nodes (f : Name → Option (α × Nat) → IO Unit) : ImportedTree α → IO Unit
  | .mod i t => ofModule i t
  | .merged k e cs => do f k e; cs.forM (nodes f)
  | .lazy k e cs => do f k e; cs.get.forM (nodes f)
where
  ofModule (i : Nat) (t : ConstTrie α) : IO Unit := do
    f t.key (t.val?.map (·, i))
    t.children.forM (ofModule i)

meta structure Said where
  there : Nat := 0
  notThere : Nat := 0
  wrong : Array Name := #[]

/-- What's at each node of `t`, and below it at names that nobody has, as the functions `finds` have it. -/
meta def check (what : String) (t : ImportedConsts α) (finds : List (Name → Option Nat)) : IO Unit := do
  let said ← IO.mkRef ({} : Said)
  let note (n : Name) (is right : Bool) := said.modify fun s =>
    { s with
      there := s.there + if is then 1 else 0
      notThere := s.notThere + if is then 0 else 1
      wrong := if right || s.wrong.size ≥ 10 then s.wrong else s.wrong.push n }
  let ask (n : Name) (e : Option (α × Nat)) : IO Unit := do
    note n e.isSome (finds.all (· n == e.map (·.2)))
    for n in [Name.str n "no such name", .num n 4711] do
      note n false (finds.all (· n == none))
  nodes ask t.tree
  let s ← said.get
  IO.println s!"{what}: {s.there} names, {s.notThere} others, wrong: {s.wrong}"

run_cmd do
  let env ← getEnv
  let (all, shown) := (env.base.private, env.base.public)
  let ofConstants (t : ImportedConsts ConstantInfo) :=
    [fun n => (t.findEntry? n).map (·.2), t.findConstModIdxCached?, fun n => (t.findConstEntryCached? n).map (·.2),
      fun n => (t.findConstCached? n).bind fun c => if (t.find? n).any (·.name == c.name) then t.findConstModIdxCached? n else some 0]
  check "constants" all.constants.map₁ (ofConstants all.constants.map₁)
  check "constants that are shown" shown.constants.map₁ (ofConstants shown.constants.map₁)
  let extra := all.importedExtraConsts
  check "other names" extra [fun n => (extra.findEntry? n).map (·.2), extra.findExtraModIdxCached?, fun n => (extra.findExtraEntryCached? n).map (·.2)]
  -- each one that the file sees is the one of the tree
  let mut wrong := 0
  for (i, d) in env.header.moduleData.toList.zipIdx.map (fun (d, i) => (i, d)) do
    for n in d.constNames do
      let some j := env.getModuleIdxFor? n | wrong := wrong + 1
      unless j.toNat ≤ i && (env.find? n).any (·.name == n) do wrong := wrong + 1
  IO.println s!"wrong: {wrong}"

import Lean
/-!
spec 012 FR45: what an import finds by a name, before anybody goes through its constants, is what they have when somebody goes through them all: each constant, the same object, and the number of the module that it's in; and nothing by
any other name.
-/
open Lean Elab Command

def ofNames (ns : Array Name) : UInt64 := ns.foldl (fun h n => mixHash h (hash n)) 7

/-- By its name, for each constant of the modules that `is` says: how many aren't found or have another name, and how many names with one more part are found. -/
def byName (env : Environment) (is : Nat → Bool) : Nat × Nat × Nat := Id.run do
  let mut (all, wrong, more) := (0, 0, 0)
  for d in env.header.moduleData, i in [0:env.header.moduleData.size] do
    unless is i do continue
    for n in d.constNames do
      all := all + 1
      let its := (env.find? n).any (·.name == n) && (env.getModuleIdxFor? n).isSome
      unless its do wrong := wrong + 1
      if (env.find? (n ++ `no.such)).isSome || (env.getModuleIdxFor? (n ++ `no.such)).isSome then more := more + 1
  return (all, wrong, more)

-- One module after another, each constant once, then every tenth module's again.
run_cmd do logInfo m!"{byName (← getEnv) (fun _ => true)}"
run_cmd do logInfo m!"{byName (← getEnv) (· % 10 == 3)}"

/-- The constants' addresses, by their names. -/
unsafe def addresses (env : Environment) (names : Array Name) : Array USize :=
  names.map fun n => ((env.find? n).map ptrAddrUnsafe).getD 0

/-- What the tree has that the import merged from its modules' own (Lean 4.37 has no maps of these): each entry, with the number of its module. -/
def entries (of : ImportedConsts α) : Std.HashMap Name (α × Nat) :=
  Id.run <| of.foldlEntriesM (fun all n e => all.insert n e) {}

-- What's found by the names is what the tree has, which somebody goes through only then.
#eval! show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleData.flatMap (·.constNames)
  let found := addresses env names
  let modules := names.map env.getModuleIdxFor?
  let map := entries env.constants.map₁
  let same := (names.zip found).foldl (fun k (n, a) => if (map[n]?).map (ptrAddrUnsafe ·.1) == some a then k + 1 else k) 0
  let there := (names.zip modules).foldl (fun k (n, m) => if (map[n]?).map (·.2) == m then k + 1 else k) 0
  -- (two modules can have one name)
  let last := map.fold (fun k n _ => if (env.find? n).isSome then k + 1 else k) 0
  logInfo m!"{names.size} {ofNames names} {same == names.size} {there == names.size} {map.size} {env.constants.map₁.size} {last == map.size}"
  let extra := entries env.toKernelEnv.importedExtraConsts
  let mut others : Nat := 0
  for (n, m) in map.toList.map (fun (n, e) => (n, e.2)) ++ (extra.toList.map fun (n, e) => (n, e.2)) do
    unless env.getModuleIdxFor? n == some m do others := others + 1
  logInfo m!"{extra.size} {others}"

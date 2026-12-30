import Lean
/-!
spec 012 FR45: what an import finds by a name, before anybody reads a map of its constants, is what the maps have: each constant, the same object, and the number of the module that it's in; and nothing by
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

-- What's found by the names is what the maps have, which are read only then.
#eval! show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleData.flatMap (·.constNames)
  let found := addresses env names
  let modules := names.map env.getModuleIdxFor?
  let map := env.constants.map₁
  let same := (names.zip found).foldl (fun k (n, a) => if (map[n]?).map ptrAddrUnsafe == some a then k + 1 else k) 0
  let there := (names.zip modules).foldl (fun k (n, m) => if env.const2ModIdx[n]? == m then k + 1 else k) 0
  -- (two modules can have one name)
  let last := map.fold (fun k n _ => if (env.find? n).isSome then k + 1 else k) 0
  logInfo m!"{names.size} {ofNames names} {same == names.size} {there == names.size} {map.size} {last == map.size}"
  let mut others : Nat := 0
  for (n, m) in env.const2ModIdx do
    unless env.getModuleIdxFor? n == some m do others := others + 1
  logInfo m!"{env.const2ModIdx.size} {others}"

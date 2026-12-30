import Lean
/-!
spec 012 FR45: Lean code that reads the imports' constants itself finds them all, though an import leaves them to be made
when somebody reads them: the names, the constants and the functions' names of one module, then of all; and how many names
there are, and in which module each is.
-/
open Lean Elab Command

def module (env : Environment) (n : Name) : ModuleData := env.header.moduleData[(env.getModuleIdx? n).get!.toNat]!

def ofNames (ns : Array Name) : UInt64 := ns.foldl (fun h n => mixHash h (hash n)) 7
/-- The same whatever order they have: that of a module's functions isn't stock Lean's in slean. -/
def ofFunctions (ns : Array Name) : UInt64 := ns.foldl (fun h n => h + mixHash 7 (hash n)) 7

-- One module's, each field in a program that reads no other one.
run_cmd do
  let ns := (module (← getEnv) `Init.Prelude).extraConstNames
  logInfo m!"{ns.size} {ofFunctions ns}"
run_cmd do
  let ns := (module (← getEnv) `Init.Prelude).constNames
  logInfo m!"{ns.size} {ofNames ns} {ns.contains ``Nat}"
run_cmd do
  let cs := (module (← getEnv) `Init.Prelude).constants
  logInfo m!"{cs.size} {ofNames (cs.map (·.name))} {cs.foldl (fun n c => n + c.levelParams.length) 0}"

-- How many names there are, before anybody has asked for one of them there. (Lean 4.37 has two trees of them, merged from the modules' own: the constants', and the functions'.)
run_cmd do logInfo m!"{(← getEnv).toKernelEnv.importedExtraConsts.size}"
run_cmd do
  let env ← getEnv
  logInfo m!"{env.constants.map₁.size} {(env.constants.map₁.findEntry? ``Nat).map fun (c, i) => (c.name, env.header.moduleNames[i]!)}"

-- All modules'.
run_cmd do
  let mut (names, constants, others) : (Nat × UInt64) × (Nat × UInt64) × (Nat × UInt64) := ((0, 7), (0, 7), (0, 7))
  let mut wrong : Nat := 0
  let env ← getEnv
  let add (at_ : Nat × UInt64) (ns : Array Name) := (at_.1 + ns.size, mixHash at_.2 (ofNames ns))
  for d in env.header.moduleData do
    others := (others.1 + d.extraConstNames.size, others.2 + ofFunctions d.extraConstNames)
  for d in env.header.moduleData do
    names := add names d.constNames
  for d in env.header.moduleData do
    constants := add constants (d.constants.map (·.name))
    unless d.constNames == d.constants.map (·.name) do wrong := wrong + 1
  logInfo m!"{names} {constants} {others} {wrong}"

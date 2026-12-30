-- lean_exe: supportInterpreter = true
import Lean
/-!
Adversarial test (spec 003 FR17, spec 044 FR18): a program imports a module with syntax of its own as an environment that lives as long as the process (`leakEnv`), parses
a term with it, frees it, and writes something else over the module's file. Then it imports that. Slean keeps such an environment for the program's next import, with the
names of the parsers that it evaluated, which lie in the freed file: it lets go of them without reading there. (Red first: a bus error at the second import.)
-/
open Lean Elab

/-- What Lean says of `text` in `env`, and the environment behind it. -/
def elaborated (env : Environment) (text : String) : IO (Environment × List String) := do
  let s ← IO.processCommands (Parser.mkInputContext text "<text>") {} (Command.mkState env)
  return (s.commandState.env, ← s.commandState.messages.toList.mapM (·.toString))

def syntaxes := "
declare_syntax_cat kept
syntax \"some \" num : kept
syntax \"kept \" kept : term
"

/-- A module that holds the number `keptNumber` alone. -/
def small (n : Nat) : ModuleData where
  isModule := false
  imports := #[{ module := `Init.Prelude }]
  constNames := #[`keptNumber]
  constants := #[.defnInfo {
    name := `keptNumber, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n, hints := .regular 1, safety := .safe }]
  extraConstNames := #[]
  entries := #[]

unsafe def run : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let (made, said) ← elaborated (env.setMainModule `KeptOne) syntaxes
  for said in said do IO.print said
  -- (written in place, as a program does that has freed the file)
  let write (m : ModuleData) : IO Unit := do
    -- (`saveModuleData` would leave out the trees of names by which Lean 4.37 finds the constants)
    saveModuleDataParts `KeptOne #[("KeptNew.olean", m)]
    IO.FS.writeBinFile "KeptOne.olean" (← IO.FS.readBinFile "KeptNew.olean")
  -- (The packages come first: stock Lean keeps the names by which it found one, and would have those in the module's own list of imports.)
  let get : IO Environment := do
    enableInitializersExecution
    importModules (loadExts := true) (leakEnv := true) (#[`Init, `Std, `Lean, `KeptOne].map ({ module := · })) {}
  let parsed (env : Environment) := (Parser.runParserCategory env `term "kept some 5").toOption.map (·.getKind)
  for n in [1, 2] do
    write (← mkModuleData made)
    let env ← get
    IO.println s!"{n}: {parsed env}"
    env.freeRegions
    write (small n)
    let env ← get
    IO.println s!"{n}: {((env.find? `keptNumber).bind (·.value?)).bind (·.rawNatLit?)}, {parsed env}"
    env.freeRegions
  IO.FS.writeFile "KeptOne.olean" ""

@[implemented_by run] opaque runSafe : IO Unit
def main : IO Unit := runSafe

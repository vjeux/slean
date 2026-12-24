-- lean_exe: supportInterpreter = true
import Lean
/-!
A program that isn't linked with Lake evaluates Lake's code, and imports Lake with its extensions (spec 035 FR33). slean's
library, which the program is linked with, has Lake's code as well, but nobody has set the variables there that it reads: it
isn't the program's, as it isn't in stock Lean. Until Dec 24, 2026 the first constant was a segmentation fault. And an
import with its extensions ran the initializers in the library instead of Lake's own definitions of them.
-/
open Lean

unsafe def say (env : Environment) (α : Type) [ToString α] (name : Name) : IO Unit := do
  match env.evalConst α {} name with
  | .ok value => IO.println s!"{name}: {value}"
  | .error e => IO.println s!"{name}: error {e}"

def registered : IO String := do
  return s!"{(← attributeMapRef.get).size} attributes, {(← persistentEnvExtensionsRef.get).size} extensions"

unsafe def run : IO Unit := do
  initSearchPath (← findSysroot)
  IO.println (← registered)
  for loadExts in [false, true] do
    if loadExts then enableInitializersExecution
    let env ← importModules #[{ module := `Lake }] {} (loadExts := loadExts)
    IO.println s!"with extensions: {loadExts}, {← registered}"
    say env String `Lake.versionStringCore
    say env String `Lake.uiVersionString
    say env System.FilePath `Lake.defaultLakeDir
    let shown ← IO.ofExcept (env.evalConst (String → String) {} `Lake.Toml.ppString)
    IO.println (shown "a \"b\"\n")
    let asBool ← IO.ofExcept (env.evalConst (String → Option Bool) {} `Lake.envToBool?)
    IO.println s!"{asBool "yes"} {asBool "off"} {asBool ""}"
    -- (functions of the program's own library, of a module whose initializer has work to do and of one that has none)
    let hidden ← IO.ofExcept (env.evalConst (Name → Bool) {} `Lean.isPrivateName)
    IO.println s!"{hidden `a} {hidden (mkPrivateName env `a)}"

@[implemented_by run] opaque runSafe : IO Unit
def main : IO Unit := runSafe

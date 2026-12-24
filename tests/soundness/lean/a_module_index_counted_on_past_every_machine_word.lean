/-
The modules behind the last index of a machine word are none, and not those from the first one on (`Environment.importPath`,
spec 002 FR35, spec 040 FR95).
-/
module
import Lean
import all Lean.Environment
import all Lean.Elab.AssertExists
open Lean

/-- The library's definition, word for word. -/
def importPath (env : Environment) (imported : Name) : Array Name := Id.run do
  let mut result := #[]
  let modData := env.header.moduleData
  let modNames := env.header.moduleNames
  if let some idx := env.getModuleIdx? imported then
    let mut target := imported
    for i in [idx.toNat + 1 : modData.size] do
      if modData[i]!.imports.any (·.module == target) then
        target := modNames[i]!
        result := result.push modNames[i]!
  return result
theorem it_is_that : @Environment.importPath = @importPath := rfl

/-- An environment of one module, which imports `m`, and says that `m` has the index `idx`. -/
def environment (idx : Nat) : Environment :=
  let module₀ : EffectiveImport := { module := `n, irPhases := .runtime, hasData := true }
  let data : ModuleData := { (default : ModuleData) with imports := #[{ module := `m }] }
  let header : EnvironmentHeader := { modules := #[module₀], moduleName2Idx := ({} : Std.HashMap Name ModuleIdx).insert `m idx, moduleData := #[data] }
  .ofKernelEnv <| by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header }
theorem it_says_otherwise : (environment (2 ^ 64 - 1)).importPath `m ≠ importPath (environment (2 ^ 64 - 1)) `m := by native_decide
theorem boom : False := it_says_otherwise (by rw [it_is_that])
#print axioms boom

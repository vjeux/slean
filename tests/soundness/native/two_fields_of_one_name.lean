/-
A structure described with two fields of one name: which of them comes first in what's registered is what the steps of Lean's `Array.qsort`
make of it (`registerStructure`, spec 002 FR36, spec 040 FR95).
-/
module
import Lean
import all Lean.Structure
import all Lean.EnvExtension
import all Lean.Environment
open Lean

/-- The library's definition, word for word: Lean 4.36's, which registers a structure once, or the one before. -/
def register (env : Environment) (e : StructureDescr) : Environment := by first
  | exact
    have : Inhabited Environment := ⟨env⟩
    if structureExt.getState env |>.snd.map.contains e.structName then
      panicWithPosWithDecl "Lean.Structure" "Lean.registerStructure" 116 4
        (toString "structure `" ++ toString e.structName ++ toString "` is already registered")
    else
      structureExt.addEntry (log := .decl e.structName) env {
        structName := e.structName
        fieldNames := e.fields.map fun e => e.fieldName
        fieldInfo  := e.fields.qsort StructureFieldInfo.lt }
  | exact
    structureExt.addEntry env {
      structName := e.structName
      fieldNames := e.fields.map fun e => e.fieldName
      fieldInfo  := e.fields.qsort StructureFieldInfo.lt }

/-- An environment with room for the states of all extensions, that of the structures an empty one. -/
def environment : Environment :=
  let extensions := Array.replicate 4000 default
  let env : Environment := .ofKernelEnv <| by first
  | exact { constants := {}, const2ModIdx := {}, extensions, irBaseExts := #[], extGens := Array.replicate 4000 0 }
  | exact { constants := {}, const2ModIdx := {}, extensions, irBaseExts := #[] }
  | exact { constants := {}, extensions, irBaseExts := #[], extGens := Array.replicate 4000 0 }
  let state : PersistentEnvExtensionState StructureInfo (Unit × StructureState) := { importedEntries := #[], state := ((), {}) }
  by first
  | exact structureExt.toEnvExtension.setState env state (log := .unlogged)
  | exact structureExt.toEnvExtension.setState env state

def twice : StructureDescr :=
  { structName := `S, fields := #[
    { fieldName := `f, projFn := `first, subobject? := none, binderInfo := .default },
    { fieldName := `f, projFn := `second, subobject? := none, binderInfo := .default }] }

theorem it_is_that : registerStructure environment twice = register environment twice := rfl

/-- The projections of the fields, in the order in which they're registered. -/
def projections (env : Environment) : List Name := match (structureExt.getState env).2.map.find? `S with
  | some info => info.fieldInfo.toList.map (·.projFn)
  | none => []

theorem it_says_otherwise : projections (registerStructure environment twice) ≠ projections (register environment twice) := by native_decide
theorem boom : False := it_says_otherwise (by rw [it_is_that])
#print axioms boom
#eval (projections (registerStructure environment twice), projections (register environment twice))

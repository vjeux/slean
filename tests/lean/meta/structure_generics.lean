import Lean
open Lean Meta

/-!
spec 004 FR3: Lean/Structure.lean's `getStructureResolutionOrder` and `getAllParentStructures`
(over the caller's dictionaries, as the compiled code builds them) and the private
`findParentProjStruct?.go`, `getPathToBaseStructure?.go`, `getStructureFieldsFlattenedAux` and
`getFnForFieldUsing?` are ported. These print slean's results, compared with Lean's.
-/

structure A where
  a : Nat
structure B extends A where
  b : Nat := 2
structure C extends A where
  c : Nat
structure D extends B, C where
  d : Nat

#eval show MetaM Unit from do
  IO.println s!"{← getStructureResolutionOrder ``D}"
  IO.println s!"{← getAllParentStructures ``D}"
  IO.println s!"{← getAllParentStructures ``A}"
  let env ← getEnv
  IO.println s!"{getStructureFieldsFlattened env ``D}"
  IO.println s!"{getStructureFieldsFlattened env ``D (includeSubobjectFields := false)}"
  IO.println s!"{getPathToBaseStructure? env ``A ``D}"
  IO.println s!"{getPathToBaseStructure? env ``Nat ``D}"
  IO.println s!"{findParentProjStruct? env ``D `toC}"
  IO.println s!"{findParentProjStruct? env ``D `toNothing}"
  IO.println s!"{getDefaultFnForField? env ``B `b}"
  IO.println s!"{getDefaultFnForField? env ``B `a}"

-- `setStructureParents`: a structure of this module, then one of another module (an error).
structure P where x : Nat
structure Q extends P where y : Nat
#eval show MetaM Unit from do
  let some info := getStructureInfo? (← getEnv) ``Q | throwError "no Q"
  IO.println s!"{info.parentInfo.map (·.structName)}"
  setStructureParents ``Q #[]
  let some info := getStructureInfo? (← getEnv) ``Q | throwError "no Q"
  IO.println s!"{info.parentInfo.map (·.structName)}"
  try setStructureParents ``Prod #[] catch e => IO.println s!"{← e.toMessageData.toString}"

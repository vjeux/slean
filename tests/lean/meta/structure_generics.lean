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

-- `computeStructureResolutionOrder`: cached, then computed for a fresh diamond.
structure D1 extends P where a : Nat
structure D2 extends P where b : Nat
structure D3 extends D1, D2 where c : Nat
#eval show MetaM Unit from do
  for n in [``D3, ``D1, ``Prod, ``Q] do
    let r ← computeStructureResolutionOrder n (relaxed := false)
    IO.println s!"{n}: {r.resolutionOrder} {r.conflicts.size}"

-- `mergeStructureResolutionOrders`: a consistent merge and an inconsistent one (C3 conflicts).
structure E1 where a : Nat
structure E2 where b : Nat
structure EX extends E1, E2
structure EY extends E2, E1
#eval show MetaM Unit from do
  for (ps, relaxed) in [(#[``D1, ``D2], false), (#[``EX, ``EY], false), (#[``EX, ``EY], true),
      (#[``EX, ``E2, ``EY], false), (#[], false)] do
    let r ← mergeStructureResolutionOrders `Z ps relaxed
    let cs := r.conflicts.map fun c => (c.isDirectParent, c.badParent, c.conflicts)
    IO.println s!"{ps} {relaxed}: {r.resolutionOrder} {cs}"

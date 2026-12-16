import Lean
open Lean Meta

/-!
spec 026 FR8: `FVarId`, `MVarId` and `LevelMVarId` keys hash and compare as Lean's derived
instances do, whichever side builds a map and whichever side probes it. Assignments and local
declarations inserted by this file's own code (through the compiled instances) are found by the
runtime's lookups (`instantiateMVars`, `instantiateLevelMVars`, `LocalContext.find?`), and the
ones `MVarId.assign` inserts are found by this file's `find?`. The names cover the anonymous name
(whose compiled hash is a folded constant), numeric and string components, and enough numeric
names to share buckets.
-/

def idNames : List Name :=
  [.anonymous, `x, `x.y, .num `x 7, .num .anonymous 3, .num `_uniq 12, .str (.num `a 1) "b"]
    ++ (List.range 40).map (fun i => .num `_uniq i)

/-- Inserts with the compiled instances (this file's code calls `PersistentHashMap.insert`). -/
def assignAll (mctx : MetavarContext) : MetavarContext := Id.run do
  let mut mctx := mctx
  let mut i := 0
  for n in idNames do
    mctx := { mctx with
      eAssignment := mctx.eAssignment.insert ⟨n⟩ (mkNatLit i)
      lAssignment := mctx.lAssignment.insert ⟨n⟩ (Level.ofNat i) }
    i := i + 1
  return mctx

def addAll (lctx : LocalContext) : LocalContext := Id.run do
  let mut lctx := lctx
  let mut i := 0
  for n in idNames do
    let d := LocalDecl.cdecl i ⟨n⟩ (.num `h i) (mkConst ``Nat) .default .default
    lctx := { lctx with fvarIdToDecl := lctx.fvarIdToDecl.insert ⟨n⟩ d }
    i := i + 1
  return lctx

#eval show MetaM Unit from do
  setMCtx (assignAll (← getMCtx))
  let mut es := #[]
  let mut ls := #[]
  for n in idNames do
    es := es.push (← instantiateMVars (mkMVar ⟨n⟩))
    ls := ls.push (← instantiateLevelMVars (mkLevelMVar ⟨n⟩))
  IO.println s!"mvars: {es}"
  IO.println s!"level mvars: {ls}"
  let lctx := addAll {}
  IO.println s!"fvars: {idNames.map fun n => (lctx.find? ⟨n⟩).map (·.userName)}"
  IO.println s!"absent: {(lctx.find? ⟨`y⟩).isSome} {(lctx.find? ⟨.num `_uniq 40⟩).isSome}"

#eval show MetaM Unit from do
  -- assigned by `MVarId.assign`, read by this file's `find?` (the compiled instances)
  let mut i := 100
  for n in idNames do
    MVarId.assign ⟨.str n "assigned"⟩ (mkNatLit i)
    i := i + 1
  let mctx ← getMCtx
  IO.println s!"assigned: {idNames.map fun n => mctx.eAssignment.find? ⟨.str n "assigned"⟩}"

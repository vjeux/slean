import Lean
open Lean

/-! spec 001 FR1: `Core.instantiateTypeLevelParams` and `Core.instantiateValueLevelParams` reuse
their cached instantiation only when the level list equals the cached one (`us == us'`). slean
tests the lists with slean-leanobj's `level_eq` directly and a shortcut for the same list object:
the same list, an equal list built anew, and lists differing in one level (a parameter, a
successor, a `max`, an `imax`, the order), each against Lean. -/

def show1 (n : Name) (us : List Level) : CoreM Unit := do
  let ci ← getConstInfo n
  let t ← Core.instantiateTypeLevelParams ci.toConstantVal us
  logInfo m!"{n} {us}: {t}"

def showV (n : Name) (us : List Level) : CoreM Unit := do
  let ci ← getConstInfo n
  let v ← Core.instantiateValueLevelParams ci us
  logInfo m!"{n} {us} value: {v}"

run_meta do
  let u := Level.param `u
  let v := Level.param `v
  let same := [u, v]
  show1 ``List.map same
  show1 ``List.map same
  show1 ``List.map [Level.param `u, Level.param `v]
  show1 ``List.map [u, Level.param `w]
  show1 ``List.map [u.succ, v]
  show1 ``List.map [mkLevelMax u v, v]
  show1 ``List.map [Level.zero, Level.one]
  show1 ``List.map [Level.zero, Level.one]
  show1 ``List.map [mkLevelIMax u v, Level.zero]
  show1 ``Prod.mk [u, v]
  show1 ``Prod.mk [v, u]
  showV ``List.length [u]
  showV ``List.length [u]
  showV ``List.length [v.succ]
  showV ``List.length [Level.param `u]

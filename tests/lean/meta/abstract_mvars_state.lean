import Lean
open Lean Meta

/-! AbstractMVars.abstractExprMVars, mkFreshId and mkFreshFVarId at `StateM State` through their
compiled entries (fetched with `evalConst`): the abstracted term, the new fvars, mvars and level
parameters, the name generator, and the expression/level maps (their `toList` order, which shows
Lean's layout) after a first run and after a second run that reuses the state. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def showState (s : AbstractMVars.State) : String :=
  s!"fvars {s.fvars.size} mvars {s.mvars.size} params {s.paramNames} next {s.nextParamIdx} \
    ngen {s.ngen.idx} emap {s.emap.toList.map (·.2)} lmap {s.lmap.toList.map (·.2)}"

#eval show MetaM Unit from do
  let absE ← getFn (Expr → AbstractMVars.State → Expr × AbstractMVars.State) ``AbstractMVars.abstractExprMVars
  let freshId ← getFn (AbstractMVars.State → Name × AbstractMVars.State) ``AbstractMVars.mkFreshId
  let freshFVarId ← getFn (AbstractMVars.State → FVarId × AbstractMVars.State) ``AbstractMVars.mkFreshFVarId
  -- Reset `ngen` to a fixed prefix so `MVarId` hashes (and `emap.toList` layout order) are
  -- independent of ambient fresh-name counts (spec 001 DEC-9).
  modifyThe Core.State fun s => { s with ngen := { namePrefix := `fixed } }
  let u ← mkFreshLevelMVar
  let ty ← mkFreshExprMVar (mkSort (mkLevelSucc u)) (userName := `T)
  let a ← mkFreshExprMVar ty
  let b ← mkFreshExprMVar (mkConst ``Nat)
  let c ← mkFreshExprMVar (mkConst ``Nat)
  let d ← mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp4 (mkConst ``ite [u]) ty a b c
  let s0 : AbstractMVars.State := { ngen := { namePrefix := `test }, lctx := {}, mctx := ← getMCtx, abstractLevels := true }
  let (e1, s1) := absE (← instantiateMVars e) s0
  IO.println s!"{e1}"
  IO.println (showState s1)
  let (e2, s2) := absE (mkApp2 (mkConst ``Nat.add) c d) s1
  IO.println s!"{e2}"
  IO.println (showState s2)
  let (n, s3) := freshId s2
  let (f, s4) := freshFVarId s3
  IO.println s!"{n} {f.name} {s4.ngen.idx}"
  let (e3, s5) := absE e { s0 with abstractLevels := false }
  IO.println s!"level mvar kept: {e3.hasLevelMVar} {showState s5}"

import Lean
open Lean Meta

/-! withNewLocalInstances (withNewLocalInstancesImp, withNewLocalInstanceImp) against Lean:
class-typed local declarations from a start index become local instances (a class found by
isClassQuick? and one behind a definition found by isClassExpensive?), others are skipped. -/

def MyInhabited := Inhabited

#eval show MetaM Unit from do
  let lctx ← getLCtx
  let fvarIds := #[← mkFreshFVarId, ← mkFreshFVarId, ← mkFreshFVarId, ← mkFreshFVarId]
  let lctx := lctx.mkLocalDecl fvarIds[0]! `a (mkApp (mkConst ``Inhabited [Level.one]) (mkConst ``Nat))
  let lctx := lctx.mkLocalDecl fvarIds[1]! `b (mkConst ``Nat)
  let lctx := lctx.mkLocalDecl fvarIds[2]! `c (mkApp (mkConst ``MyInhabited [Level.one]) (mkConst ``Bool))
  let lctx := lctx.mkLocalDecl fvarIds[3]! `d (mkApp (mkConst ``Inhabited [Level.one]) (mkConst ``String))
  let fvars := fvarIds.map mkFVar
  withLCtx lctx (← getLocalInstances) do
    let show_ (label : String) : MetaM Unit := do
      let insts ← getLocalInstances
      IO.println s!"{label}: {← insts.mapM fun i => return s!"{i.className}:{← ppExpr i.fvar}"}"
    withNewLocalInstances fvars 0 (show_ "from 0")
    withNewLocalInstances fvars 2 (show_ "from 2")
    withNewLocalInstances fvars 4 (show_ "from 4")

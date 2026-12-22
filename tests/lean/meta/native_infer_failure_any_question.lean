import Lean

/-!
spec 027 FR41: an inference that fails inside any native question throws what Meta's `inferType`
throws there, not the engine's decline: `isDefEq` eta-expanding against an unknown constant
(`inferType` of it throws unknown constant) and `simp` of a term holding a metavariable the
context does not declare (unknown metavariable); a `rewrite` whose motive's check infers such a
constant reports the motive as not type correct. The output is reference Lean's.
-/

open Lean Meta

def report (what : String) (x : MetaM MessageData) : MetaM Unit := do
  try
    logInfo m!"{what}: {← x}"
  catch ex =>
    logInfo m!"{what} threw: {ex.toMessageData}"

#eval show MetaM Unit from do
  let idFun := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  report "isDefEq" do
    return m!"{← isDefEq idFun (mkConst `nope)}"
  let e := mkApp (mkConst ``Nat.succ) (mkMVar ⟨`nope⟩)
  report "simp" do
    let (r, _) ← Meta.simp e (← Simp.mkContext)
    return m!"{r.expr}"
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
  withLocalDeclD `h (← mkEq a b) fun h => do
    let y := mkLet `y (mkConst ``Nat) (mkApp (mkConst `nope) a) (mkBVar 0)
    let e := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) y (mkNatLit 0)
    let g ← mkFreshExprSyntheticOpaqueMVar e
    report "rewrite" do
      let r ← g.mvarId!.rewrite e h
      return m!"{r.eNew}"

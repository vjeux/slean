import Lean
/-! spec 027 FR26: `Sym.isDefEqI` keeps each answer by the two terms' addresses, as Lean's does, also
for terms with metavariables: asked again, it is the first answer, whatever was assigned since. -/
open Lean Meta Sym
axiom x : Nat

def twice (a b : Expr) (between : MetaM Unit) : SymM Unit := do
  let r ← Sym.isDefEqI a b
  between
  logInfo m!"{r}, then {← Sym.isDefEqI a b}, asked by Meta {← Meta.isDefEqI a b}"

run_meta SymM.run do
  let (m, n) := (← mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat), mkConst ``x)
  twice m n (m.mvarId!.assign n)
run_meta SymM.run do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  twice m (mkConst ``x) (pure ())
run_meta SymM.run do
  withOptions (·.set `trace.Meta.isDefEq true) <| twice (mkConst ``x) (mkConst ``x) (pure ())

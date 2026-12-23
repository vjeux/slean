import Lean
/-! spec 027 FR20: each check that an instance is `Nat`'s own (`matchesInstance`) is a step of its own
in the trace, also where the question made the same check before. -/
open Lean Meta
axiom x : Nat
axiom y : Nat
opaque f : Nat → Nat

def ask (a b : MetaM Expr) : MetaM Unit := do
  let (a, b) := (← a, ← b)
  let r ← withOptions (·.set `trace.Meta.isDefEq true) (isDefEq a b)
  logInfo m!"{r}"

def plus (a : Expr) (k : Nat) : Expr := mkNatAdd a (mkNatLit k)
run_meta ask (pure (plus (mkConst ``x) 2)) (pure (plus (plus (mkConst ``y) 1) 1))
run_meta ask (pure (mkApp (mkConst ``f) (plus (mkConst ``x) 2))) (pure (mkApp (mkConst ``f) (plus (plus (mkConst ``x) 1) 1)))
run_meta ask (pure (plus (mkConst ``x) 3)) (pure (mkApp (mkConst ``f) (plus (mkConst ``x) 3)))

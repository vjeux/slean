import Lean

/-!
spec 027 FR41: a native `inferType` that fails where Meta's does throws Meta's error: function
expected, invalid projection (an index past the fields, and a structure not the projection's),
incorrect number of universe levels, unknown constant (with and without levels), unknown free
variable, unknown metavariable, unexpected bound variable, type expected (a `∀`'s domain); and
answers a beta-reducible application and a `let` as Meta does. The output is reference Lean's.
Positive control: the engine's own declines report "internal error: the native `inferType`
declined" instead.
-/

open Lean Meta

structure P where
  x : Nat
  y : Nat

def report (e : Expr) : MetaM Unit := do
  try
    let t ← inferType e
    logInfo m!"{e} : {t}"
  catch ex =>
    logInfo m!"error: {ex.toMessageData}"

#eval report (mkApp (mkConst ``Nat.zero) (mkConst ``Nat.zero))
#eval report (mkProj ``P 2 (mkApp2 (mkConst ``P.mk) (mkNatLit 1) (mkNatLit 2)))
#eval report (mkProj ``Prod 0 (mkApp2 (mkConst ``P.mk) (mkNatLit 1) (mkNatLit 2)))
#eval report (mkConst ``List.nil)
#eval report (mkConst ``List.nil [Level.zero, Level.zero])
#eval report (mkConst `noSuchConstant [Level.zero])
#eval report (mkConst `noSuchConstant)
#eval report (mkFVar ⟨`noSuchFVar⟩)
#eval report (mkMVar ⟨`noSuchMVar⟩)
#eval report (mkBVar 0)
#eval report (mkForall `x .default (mkNatLit 1) (mkConst ``Nat))
#eval report (mkApp (mkLambda `x .default (mkConst ``Nat) (mkBVar 0)) (mkNatLit 3))
#eval report (mkLet `x (mkConst ``Nat) (mkNatLit 3) (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0)))

import Lean

/-!
spec 027 FR41: a native `inferType` answers with Meta's objects: an application's type holds
the very argument objects (for two objects of one term with a metavariable, each its own), a
second call on a term without metavariables answers the object Meta's cache filed, and a free
variable's type is its declaration's object. `grind` keys its E-graph by address. The output is
reference Lean's.
-/

open Lean Meta

unsafe def sameObj (a b : Expr) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

unsafe def probe : MetaM Unit := do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  -- two objects of one term (with a metavariable: Meta's cache keeps no type of it)
  let x1 := mkApp2 (mkConst ``Nat.add) m (mkNatLit 2)
  let x2 := mkApp2 (mkConst ``Nat.add) m (mkNatLit 2)
  let refl (x : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) x
  let t1 ← inferType (refl x1)
  let t2 ← inferType (refl x2)
  logInfo m!"{t1}: the first's arguments {sameObj t1.appArg! x1}, the second's {sameObj t2.appArg! x2 && sameObj t2.appFn!.appArg! x2}"
  -- without metavariables a second call answers the object Meta's cache filed
  let y := mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 2)
  let u1 ← inferType (refl y)
  let u2 ← inferType (refl y)
  logInfo m!"{u1}: cached {sameObj u1 u2}"
  -- a free variable's type is its declaration's object
  withLocalDeclD `z (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) fun z => do
    let ty ← z.fvarId!.getType
    let t ← inferType z
    logInfo m!"{t}: the declaration's object {sameObj t ty}"

#eval probe

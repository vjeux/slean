import Lean

/-!
spec 036 FR5: `Lean.Core.transform` at Lean v4.37.0 (Lean/Meta/Transform.lean) rebuilds an
application with `Expr.mapAppN`, so an application that comes back unchanged is the application
itself (pointer-equal), where v4.36 built a copy with `mkAppN`. `Core.betaReduce`,
`eraseInaccessibleAnnotations`, `erasePatternRefAnnotations`, `unfoldDeclsFrom` and
`unfoldIfArgIsAppOf` run on it.
-/

open Lean Meta

def app : Expr := mkAppN (mkConst ``Nat.add) #[mkNatLit 1, mkNatLit 2]

unsafe def sameObject (e e' : Expr) : Bool :=
  ptrAddrUnsafe e == ptrAddrUnsafe e'

#eval show MetaM Bool from do
  let e := app
  return unsafe sameObject e (← Core.betaReduce e)

#eval show MetaM Bool from do
  let e := mkApp (mkConst ``Nat.succ) app
  return unsafe sameObject e (← eraseInaccessibleAnnotations e)

#eval show MetaM Bool from do
  let e := mkApp (mkConst ``Nat.succ) app
  return unsafe sameObject e (← erasePatternRefAnnotations e)

-- An application whose argument reduces is rebuilt.
#eval show MetaM Bool from do
  let e := mkApp (mkConst ``Nat.succ) (mkApp (.lam `x (mkConst ``Nat) (.bvar 0) .default) (mkNatLit 3))
  let e' ← Core.betaReduce e
  return !(unsafe sameObject e e') && e' == mkApp (mkConst ``Nat.succ) (mkNatLit 3)

-- Annotations inside an application are erased.
#eval show MetaM Bool from do
  let e := mkApp (mkConst ``Nat.succ) (mkInaccessible (mkNatLit 4))
  return (← eraseInaccessibleAnnotations e) == mkApp (mkConst ``Nat.succ) (mkNatLit 4)

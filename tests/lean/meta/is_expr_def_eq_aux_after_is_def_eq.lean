import Lean
/-!
spec 027 FR59: `isExprDefEqAux` asked by a program after `isDefEq`, or after itself: it doesn't empty the caches, so an answer
of the question before is still there, whatever became reducible or was assigned since.
-/
open Lean Meta

@[irreducible] def hid : Nat := 5
def pl : Nat := 5
opaque f : Nat → Nat
opaque g : Nat → Nat

def five := mkNatLit 5
def h := mkConst ``hid

-- not equal, then reducible, then asked again without `isDefEq`'s emptying of the cache
run_meta do
  let a ← isDefEq h five
  setReducibilityStatus ``hid .reducible
  let b ← isExprDefEqAux h five
  let c ← isDefEq h five
  let d ← isExprDefEqAux h five
  logInfo m!"{a} {b} {c} {d}"

-- the same inside one term, after another question
run_meta do
  let t := mkApp (mkConst ``f) h
  let s := mkApp (mkConst ``f) five
  let a ← isDefEq t s
  setReducibilityStatus ``hid .reducible
  let b ← isExprDefEqAux t s
  let b' ← isExprDefEqAux h five
  let c ← isDefEq t s
  logInfo m!"{a} {b} {b'} {c}"

-- a free variable whose type is a metavariable assigned between the two
run_meta do
  let ty ← mkFreshExprMVar (mkSort 1)
  withLocalDeclD `x ty fun x => withLocalDeclD `y (mkConst ``PUnit [1]) fun y => do
    let a ← isDefEq x y
    let a' ← isExprDefEqAux x y
    ty.mvarId!.assign (mkConst ``PUnit [1])
    let b ← isExprDefEqAux x y
    let c ← isDefEq x y
    logInfo m!"{a} {a'} {b} {c}"

-- an instance found between the two
class K (α : Type) where k : Nat
run_meta do
  let i ← mkFreshExprMVar (mkApp (mkConst ``K) (mkConst ``Nat)) .synthetic
  let e := mkApp2 (mkConst ``K.k) (mkConst ``Nat) i
  let a ← isDefEq e five
  let a' ← isExprDefEqAux e five
  let nat := mkConst ``Nat
  addDecl <| .defnDecl { name := `inst1, levelParams := [], type := mkApp (mkConst ``K) nat, value := mkApp2 (mkConst ``K.mk) nat five, hints := .abbrev, safety := .safe }
  setReducibilityStatus `inst1 .instanceReducible
  addInstance `inst1 .global 1000
  let b ← isExprDefEqAux e five
  let c ← isDefEq e five
  logInfo m!"{a} {a'} {b} {c}"

-- another transparency, another configuration
run_meta do
  let a ← withReducible <| isDefEq (mkConst ``pl) five
  let b ← isExprDefEqAux (mkConst ``pl) five
  let c ← withReducible <| isExprDefEqAux (mkConst ``pl) five
  let d ← withTransparency .all <| isExprDefEqAux h five
  let e ← isExprDefEqAux h five
  logInfo m!"{a} {b} {c} {d} {e}"

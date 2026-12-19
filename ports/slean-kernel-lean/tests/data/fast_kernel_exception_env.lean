-- spec 014 FR31: an inductive block's rejection holds Lean's kernel's environment then, with the
-- block's types (and its auxiliary types for a nested occurrence) declared: the names it prints
-- resolve there, as in Aeneas' Data/ListN.lean, where `E2` prints shortened inside its namespace.
import Lean
open Lean Meta

namespace A.B

run_meta do
  let e2 := mkConst `A.B.E2
  let listE2 := mkApp (mkConst ``List [Level.zero]) e2
  let bad := mkApp (mkConst ``Nat.succ) (← mkArrow e2 (mkConst ``Nat))
  let ctorTy := mkForall `h .default bad e2
  let ctor : Constructor := { name := `A.B.E2.mk, type := ctorTy }
  let ctor2 : Constructor := { name := `A.B.E2.mk2, type := mkForall `l .default listE2 e2 }
  let ty : InductiveType := { name := `A.B.E2, type := mkSort Level.one, ctors := [ctor2, ctor] }
  addDecl (.inductDecl [] 0 [ty] false)

run_meta do
  let e3 := mkConst `A.B.E3
  let bad := mkApp (mkConst ``Nat.succ) (← mkArrow e3 (mkConst ``Nat))
  let ctor : Constructor := { name := `A.B.E3.mk, type := mkForall `h .default bad e3 }
  let ty : InductiveType := { name := `A.B.E3, type := mkSort Level.one, ctors := [ctor] }
  addDecl (.inductDecl [] 0 [ty] false)

end A.B

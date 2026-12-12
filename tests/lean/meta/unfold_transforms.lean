import Lean
open Lean Meta

/-! Transform's unfoldIfArgIsAppOf and unfoldDeclsFrom against Lean: a theorem applied to an
unsaturated application of a listed function is unfolded, other applications are kept, and a
definition only present in a bigger environment is unfolded from it. -/

theorem foo_thm (f : Nat → Nat) : f = f := rfl
def g (n : Nat) : Nat := n

#eval show MetaM Unit from do
  let r ← unfoldIfArgIsAppOf #[``g] 0 (mkApp (mkConst ``foo_thm) (mkConst ``g))
  IO.println s!"{← ppExpr r}"
  let r ← unfoldIfArgIsAppOf #[``g] 0 (mkApp (mkConst ``foo_thm) (mkConst ``Nat.succ))
  IO.println s!"{← ppExpr r}"
  let r ← unfoldIfArgIsAppOf #[``g] 0 (mkApp (mkConst ``foo_thm) (mkApp (mkConst ``g) (mkNatLit 1)))
  IO.println s!"{← ppExpr r}"
  let bigger ← withoutModifyingEnv do
    let val : DefinitionVal := { name := `tmpDef, levelParams := [], type := (mkConst ``Nat), value := (mkApp (mkConst ``Nat.succ) (mkNatLit 6)), hints := .abbrev, safety := .safe }
    addDecl (.defnDecl val)
    getEnv
  let r ← unfoldDeclsFrom bigger (mkApp2 (mkConst ``Nat.add) (mkConst `tmpDef) (mkConst `tmpDef))
  IO.println s!"{← ppExpr r}"
  IO.println s!"{(← getEnv).contains `tmpDef}"

import Lean
open Lean Meta

/-! getMVarsAtDecl visits a declaration's expressions in Declaration.foldExprM's order (type, then
value; inductive types, then their constructors), against Lean. -/

#eval show MetaM Unit from do
  let m1 ← mkFreshExprMVar (mkConst ``Nat) (userName := `a)
  let m2 ← mkFreshExprMVar (mkConst ``Nat) (userName := `b)
  let m3 ← mkFreshExprMVar (mkSort 1) (userName := `c)
  let ty ← mkArrow m3 (mkConst ``Nat)
  let val := mkLambda `x .default m3 (mkApp2 (mkConst ``Nat.add) m2 m1)
  let d := Declaration.defnDecl { name := `foo, levelParams := [], type := ty, value := val, hints := .opaque, safety := .safe }
  let ids ← getMVarsAtDecl d
  IO.println s!"{← ids.mapM fun i => return (← i.getDecl).userName}"
  let d2 := Declaration.axiomDecl { name := `bar, levelParams := [], type := mkApp2 (mkConst ``Nat.add) m1 m2, isUnsafe := false }
  IO.println s!"{← (← getMVarsAtDecl d2).mapM fun i => return (← i.getDecl).userName}"
  let d3 := Declaration.mutualDefnDecl [{ name := `p, levelParams := [], type := m3, value := m2, hints := .opaque, safety := .safe },
    { name := `q, levelParams := [], type := mkConst ``Nat, value := m1, hints := .opaque, safety := .safe }]
  IO.println s!"{← (← getMVarsAtDecl d3).mapM fun i => return (← i.getDecl).userName}"
  IO.println s!"{(← getMVarsAtDecl .quotDecl).size}"

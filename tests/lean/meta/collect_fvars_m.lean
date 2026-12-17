import Lean
open Lean Meta

/-! Expr.collectFVars and LocalDecl.collectFVars (`StateRefT CollectFVars.State MetaM`) against
Lean: the free variables of an expression after instantiating its metavariables (an assigned
metavariable contributes its value's variables), accumulated across calls, and a let
declaration's type and value. -/

#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => do
  withLocalDeclD `b (mkConst ``Nat) fun b => do
  withLetDecl `c (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) a b) fun c => do
    let mvar ← mkFreshExprMVar (mkConst ``Nat)
    mvar.mvarId!.assign b
    let e := mkApp2 (mkConst ``Nat.mul) a mvar
    let (_, s) ← (e.collectFVars).run {}
    IO.println s!"{← s.fvarIds.mapM fun f => do pure (toString (← f.getUserName))}"
    let (_, s) ← (do e.collectFVars; c.collectFVars).run {}
    IO.println s!"{← s.fvarIds.mapM fun f => do pure (toString (← f.getUserName))}"
    let decl ← c.fvarId!.getDecl
    let (_, s) ← (decl.collectFVars).run {}
    IO.println s!"{← s.fvarIds.mapM fun f => do pure (toString (← f.getUserName))}"
    let (_, s) ← ((← a.fvarId!.getDecl).collectFVars).run {}
    IO.println s!"{s.fvarIds.size}"

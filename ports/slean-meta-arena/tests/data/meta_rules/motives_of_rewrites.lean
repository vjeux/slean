import Lean

/-!
From v4.37.0 on, `rw` checks only the parts of its motive that its variable is in (`checkMotive?` of
src/Lean/Meta/Tactic/Rewrite.lean), and the whole motive where that says nothing. Before, it checked the whole motive.
-/

open Lean Meta Elab Command Term

opaque f : Nat → Nat → Nat
opaque g : Bool → Nat
opaque v : (n : Nat) → Fin (n + 1)
opaque p : (n : Nat) → Fin (n + 1) → Nat

/-- Rewrites `a` to `b` in `term a = 1`. -/
def ask (what : String) (term : Expr → MetaM Expr) : CommandElabM Unit := liftTermElabM do
  let nat := Lean.mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
    withLocalDeclD `h (← mkEq a b) fun h => do
      let goal := mkApp3 (Lean.mkConst ``Eq [1]) nat (← term a) (mkNatLit 1)
      let m ← mkFreshExprMVar goal
      let answer ← try
          pure s!"{← ppExpr (← m.mvarId!.rewrite goal h).eNew}"
        catch ex =>
          let text ← ex.toMessageData.toString
          let why := "motive is not type correct"
          pure s!"refused, {if (text.splitOn why).length > 1 then why else text}"
      IO.println s!"{what}: {answer}"

#eval ask "a well typed term" fun a => return mkApp2 (Lean.mkConst ``f) a a
#eval ask "an ill typed part without the variable" fun a =>
  return mkApp2 (Lean.mkConst ``f) a (mkApp (Lean.mkConst ``g) (mkNatLit 3))
#eval ask "an ill typed part with the variable" fun a => return mkApp2 (Lean.mkConst ``f) a (mkApp (Lean.mkConst ``g) a)
#eval ask "a dependent argument with the variable" fun a =>
  return mkApp2 (Lean.mkConst ``p) a (mkApp (Lean.mkConst ``v) a)
#eval ask "a dependent argument for another number" fun a =>
  return mkApp2 (Lean.mkConst ``f) (mkApp2 (Lean.mkConst ``p) (mkNatLit 2) (mkApp (Lean.mkConst ``v) (mkNatLit 2))) a
#eval ask "under a binder that has the variable in its type" fun a => do
  withLocalDeclD `x (mkApp (Lean.mkConst ``Fin) a) fun x => do
    let empty ← mkAppOptM ``List.nil #[← inferType x]
    mkAppM ``f #[a, ← mkAppM ``List.length #[← mkAppM ``List.map #[← mkLambdaFVars #[x] a, empty]]]

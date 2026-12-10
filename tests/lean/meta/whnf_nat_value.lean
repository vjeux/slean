import Lean
open Lean Meta

/-! withNatValue, reduceUnaryNatOp and whnfEasyCases against Lean: a numeral reached by whnf, a
term with a free variable (none), an assigned metavariable instantiated first, and the easy
cases (a lambda returned as is, an application handed to the continuation, mdata stripped). -/

#eval show MetaM Unit from do
  let r ← reduceUnaryNatOp (· * 3) (← mkAppM ``Nat.succ #[mkNatLit 4])
  IO.println s!"{r}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    IO.println s!"{← reduceUnaryNatOp (· + 1) x}"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign (mkNatLit 7)
  IO.println s!"{← withNatValue m fun n => return some (n + 100)}"
  IO.println s!"{← withNatValue (mkConst ``Nat.zero) fun n => return some (n + 1)}"
  let lam := Expr.lam `y (mkConst ``Nat) (.bvar 0) .default
  IO.println s!"{← whnfEasyCases lam fun _ => return mkConst ``Bool.true}"
  IO.println s!"{← whnfEasyCases (mkApp (mkConst ``Nat.succ) (mkNatLit 1)) fun e => return mkApp e e}"
  IO.println s!"{← whnfEasyCases (mkAnnotation `foo (mkNatLit 3)) fun _ => return mkConst ``Bool.false}"

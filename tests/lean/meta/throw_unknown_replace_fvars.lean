import Lean
open Lean Meta

/-! FVarId.throwUnknown's message and Expr.replaceFVarsM, against Lean. -/

#eval show MetaM Unit from do
  try
    let _ ← (FVarId.mk `bogus).getDecl
  catch ex => IO.println (← ex.toMessageData.toString)
  try
    let _ ← (FVarId.mk `bogus).throwUnknown (α := Nat)
  catch ex => IO.println (← ex.toMessageData.toString)
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let e ← mkAppM ``HAdd.hAdd #[x, y]
    IO.println s!"{← ppExpr (← e.replaceFVarsM #[x, y] #[mkNatLit 3, mkNatLit 4])}"
    IO.println s!"{← ppExpr (← e.replaceFVarsM #[y] #[x])}"

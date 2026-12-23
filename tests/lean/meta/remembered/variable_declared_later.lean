import Lean
/-!
spec 027 FR43: a variable without a declaration when it is first asked about, and with one in the next question's context.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {(← e.toMessageData.toString).takeWhile (· != '`')}"
  IO.println s!"{what}: {r}"

run_meta do
  let nat := mkConst ``Nat
  let (lctx, x) ← withLetDecl `x nat (mkNatLit 3) fun x => return (← getLCtx, x)
  let e := mkApp (mkLambda `y .default nat (.bvar 0)) x
  tell "outside" do return s!"{← ppExpr (← whnfCore e)}"
  withLCtx lctx {} do
    tell "inside" do return s!"{← ppExpr (← whnfCore e)} {← ppExpr (← whnf e)} {← isDefEq e (mkNatLit 3)}"
  tell "outside again" do return s!"{← ppExpr (← whnfCore e)}"
  tell "outside, isDefEq" do return s!"{← isDefEq e (mkNatLit 3)}"

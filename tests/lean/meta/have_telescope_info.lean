import Lean
open Lean Meta

/-! getHaveTelescopeInfo, HaveTelescopeInfo.computeFixedUsed and the private
SimpHaveResult.toResult against Lean: a `have` telescope's per-have dependency sets (their
`toList` order, which shows Lean's layout), levels and body type, the fixed/used `have`s with and
without keepUnused, and the results for modified and unmodified telescopes (toResult fetched with
`evalConst`, its argument a structure of the same layout). -/

structure FakeSimpHaveResult where
  expr : Expr
  exprType : Expr
  exprInit : Expr
  exprResult : Expr
  proof : Expr
  modified : Bool

def showResult : MonadSimp.Result → MetaM String
  | .rfl => return "rfl"
  | .step e h => return s!"step {← ppExpr e} proof {h.getAppFn}"

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

set_option linter.unusedVariables false in
def tele : Nat :=
  have a := 1
  have b := a + 1
  have c := 5
  have d := b + a
  have e : Fin (d + 1) := 0
  have f := c
  have g := f + f + f
  have h := 0
  have i := a + b + c + d + f + g + h
  e.val + i

#eval show MetaM Unit from do
  let some v := (← getConstInfo ``tele).value? | throwError "no value"
  let info ← getHaveTelescopeInfo v
  IO.println s!"{info.haveInfo.size} haves"
  for h in info.haveInfo do
    IO.println s!"{h.decl.userName}: type {h.typeBackDeps.toList} value {h.valueBackDeps.toList} level {h.level}"
  IO.println s!"body deps {info.bodyDeps.toList} body type deps {info.bodyTypeDeps.toList} level {info.level}"
  IO.println s!"{← ppExpr info.bodyType}"
  let (fixed, used) ← info.computeFixedUsed (keepUnused := false)
  IO.println s!"fixed {fixed} used {used}"
  let (fixed2, used2) ← info.computeFixedUsed (keepUnused := true)
  IO.println s!"fixed {fixed2} used {used2}"
  let toResult ← getFn (Level → Expr → NonScalar → Bool → MetaM MonadSimp.Result) (((((`_private.Lean.Meta.HaveTelescope).mkNum 0 |>.mkStr "Lean") |>.mkStr "Meta") |>.mkStr "SimpHaveResult") |>.mkStr "toResult")
  let nat := mkConst ``Nat
  let src ← mkLetFVars (generalizeNondepLet := false) #[] (mkNatLit 3)
  let srcHave := mkHave `x nat (mkNatLit 1) (mkNatLit 3)
  let r1 : FakeSimpHaveResult := { expr := mkNatLit 4, exprType := nat, exprInit := mkNatLit 3, exprResult := srcHave, proof := mkConst ``True.intro, modified := true }
  for keep in [true, false] do
    let r ← toResult Level.one srcHave (unsafe unsafeCast r1) keep
    IO.println s!"modified keep={keep}: {← showResult r}"
  let r2 : FakeSimpHaveResult := { r1 with modified := false }
  for keep in [true, false] do
    let r ← toResult Level.one srcHave (unsafe unsafeCast r2) keep
    IO.println s!"unmodified keep={keep}: {← showResult r}"
  let r3 ← toResult Level.one src (unsafe unsafeCast { r2 with exprResult := src }) false
  IO.println s!"no haves: {← showResult r3}"

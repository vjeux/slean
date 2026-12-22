import Lean

/-!
spec 023 FR34: type class resolution on a type that is not a class throws Lean's `type class
instance expected` (`getInstances`, on the body of the type's telescope), the same exception,
not a failure: `synthInstance?` on `True`, on `Prop`, on a metavariable and on a function type
into `True`, while a class still answers.
-/

open Lean Meta

def ask (ty : Expr) : MetaM Unit := do
  let r ← try
      let x ← synthInstance? ty
      pure s!"answered, none: {x.isNone}"
    catch e => pure s!"threw: {← e.toMessageData.toString}"
  IO.println r

#eval show MetaM Unit from do
  ask (mkConst ``True)
  ask (mkSort .zero)
  ask (← mkFreshExprMVar (mkSort (.succ .zero)))
  ask (mkForall `n .default (mkConst ``Nat) (mkConst ``True))
  ask (mkApp (mkConst ``Inhabited [.succ .zero]) (mkConst ``Nat))

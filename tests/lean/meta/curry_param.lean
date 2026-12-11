import Lean
open Lean Meta

/-! ArgsPacker.curryParam against Lean: the curried motives brought into scope (one per function,
named `motive1`, `motive2` for several), the packed motive applied to the value, the
instantiated type, and the errors on a non-forall type or packed motive. -/

#eval show MetaM Unit from do
  let packer : ArgsPacker := { varNamess := #[#[`x, `y], #[`z]] }
  let dom ← mkAppM ``PSum #[← mkAppM ``PSigma #[.lam `x (mkConst ``Nat) (mkConst ``Nat) .default], mkConst ``Bool]
  let motiveTy ← mkArrow dom (mkSort Level.zero)
  let ty := Expr.forallE `motive motiveTy (mkConst ``True) .default
  ArgsPacker.curryParam packer (mkConst ``True.intro) ty fun motives value type => do
    IO.println s!"motives: {← motives.mapM fun m => return s!"{← ppExpr m} : {← ppExpr (← inferType m)}"}"
    IO.println s!"value: {← ppExpr value}"
    IO.println s!"type: {← ppExpr type}"
  try
    discard <| ArgsPacker.curryParam packer (mkConst ``True.intro) (mkConst ``True) fun _ v _ => return v
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
  try
    discard <| ArgsPacker.curryParam packer (mkConst ``True.intro) (.forallE `m (mkConst ``Nat) (mkConst ``True) .default) fun _ v _ => return v
  catch e => IO.println s!"error: {← e.toMessageData.toString}"

mutual
def ev : Nat → Bool | 0 => true | n+1 => od n
def od : Nat → Bool | 0 => false | n+1 => ev n
end
#check @ev.induct

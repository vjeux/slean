module

import Lean.Elab.Deriving.ToExpr

public import Init.Data.Float
public import Init.Data.FloatArray
public import Lean.Expr
public import Lean.ToExpr
public import Lean.Elab.Term.TermElabM
public import Lean.Meta.Eval
public import Lean.Meta.CollectMVars
public import Lean.Elab.SyntheticMVars

namespace Lean.Runtime

open Lean Elab Term Meta

/-- The `Expr` for `α`, resolved when the first-stage program is compiled. -/
public class TypeExpr (α : Type) where
  typeExpr : Expr

public instance [ToExpr α] : TypeExpr α where
  typeExpr := ToExpr.toTypeExpr (α := α)

public instance {α β : Type} [TypeExpr α] [TypeExpr β] : TypeExpr (α → β) where
  typeExpr := mkForall `x BinderInfo.default (TypeExpr.typeExpr α) (TypeExpr.typeExpr β)

public section
deriving instance ToExpr for Ordering
deriving instance ToExpr for Sum
deriving instance ToExpr for Except
deriving instance ToExpr for ULift
end

public instance : ToExpr Float where
  toTypeExpr := mkConst ``Float
  toExpr f := mkApp (mkConst ``Float.ofBits) (toExpr f.toBits)

public instance : ToExpr Float32 where
  toTypeExpr := mkConst ``Float32
  toExpr f := mkApp (mkConst ``Float32.ofBits) (toExpr f.toBits)

public instance : ToExpr ByteArray where
  toTypeExpr := mkConst ``ByteArray
  toExpr b := mkApp (mkConst ``ByteArray.mk) (toExpr b.data)

public instance : ToExpr FloatArray where
  toTypeExpr := mkConst ``FloatArray
  toExpr a := mkApp (mkConst ``FloatArray.mk) (toExpr a.data)

public instance : ToExpr Empty where
  toTypeExpr := mkConst ``Empty
  toExpr := Empty.elim

/-- Elaborate `stx` at the first-stage type `α`, compile it, and return the value. -/
public unsafe def compile {α : Type} [TypeExpr α] (stx : Syntax) : TermElabM α := do
  let ty := TypeExpr.typeExpr α
  let e ← Term.elabTermEnsuringType stx (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if (← Term.logUnassignedUsingErrorInfos (← Meta.getMVars e)) then
    throwAbortTerm
  if (← Core.getMessageLog).hasErrors then
    throwError "type check failed"
  Meta.evalExpr α ty e

end Lean.Runtime

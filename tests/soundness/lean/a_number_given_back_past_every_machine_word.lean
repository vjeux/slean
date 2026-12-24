/-
An index past every machine word comes back as it is (`IndPredBelow.isIH`, spec 002 FR35, spec 040 FR95).
-/
module
import Lean
import all Lean.Expr
import all Lean.Meta.IndPredBelow
open Lean Meta

/-- The library's definition, word for word. -/
def isIH (type : Expr) (ctx : IndPredBelow.Context) : Option Nat := do
  let .fvar f := type.getForallBody.getAppFn | none
  ctx.motiveToIdx.get? f
theorem it_is_that : @IndPredBelow.isIH = @isIH := rfl

def motive : Expr := .fvar ⟨`motive⟩
def context (i : Nat) : IndPredBelow.Context :=
  { levelParams := [], largeElim := false, params := #[], motives := #[], motiveToIdx := ({} : FVarIdMap Nat).insert ⟨`motive⟩ i
    minors := #[], recNames := #[], belowNames := #[], brecOnNames := #[] }
theorem it_says_otherwise : IndPredBelow.isIH motive (context (2 ^ 64)) ≠ isIH motive (context (2 ^ 64)) := by native_decide
theorem boom : False := it_says_otherwise (by rw [it_is_that])
#print axioms boom

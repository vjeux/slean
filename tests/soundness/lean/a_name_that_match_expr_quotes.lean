module
import all Lean.Elab.MatchExpr
import all Init.Prelude
import all Init.Meta.Defs
import Lean
open Lean Elab Term MatchExpr

/-! spec 023 FR93: an identifier of a quotation has with it what Lean's own quotation resolves it to. `match_expr`'s expansion calls
`Expr.cleanupAnnotations`, which Lean 4.37.0 resolves to a function and to the namespace of its name; slean for 4.37.0 up to 1.12.0
had the function alone, as Lean had until 4.36.0. -/

def ctx : Macro.Context :=
  { methods := default, quotContext := `M, currMacroScope := 7, ref := .missing, currRecDepth := 0, maxRecDepth := 100 }
/-- What the quotation resolved the function in `let __discr := Expr.cleanupAnnotations $discr` to, counted. -/
def notes (s : Syntax) : Nat := match s[3][2][0][4][0] with
  | .ident _ _ _ ps => ps.length
  | _ => 0
/-- Whatever `loop` answers (it's `partial`): an error, or a syntax in which that name stands for two things. -/
def good : Bool := match generate ⟨.missing⟩ [] { rhs := .missing } ctx default with
  | .ok s _ => notes s == 2
  | .error _ _ => true
#eval good
theorem slow : good = true := by
  unfold good generate
  simp [List.mapM, List.mapM.loop, pure, bind, EStateM.pure, EStateM.bind, ReaderT.pure, ReaderT.bind,
    MonadRef.mkInfoFromRefPos, getCurrMacroScope, MonadQuotation.getContext, getRef, MonadRef.getRef, ctx, read, readThe,
    MonadReaderOf.read, ReaderT.read]
  cases generate.loop _ _ _ _ _ <;> rfl
theorem fast : good = false := by native_decide
theorem no : False := by have := slow.symm.trans fast; contradiction
#print axioms no

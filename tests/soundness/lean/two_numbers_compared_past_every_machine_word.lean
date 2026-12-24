/-
A parameter's index and a number of parameters, both past every machine word, are compared as they are (`isNextArgAccessible`,
spec 002 FR35, spec 040 FR95).
-/
module
import Lean
import all Lean.Elab.PatternVar
open Lean Elab Term CollectPatternVars

/-- The library's definition, word for word. -/
def isNextArgAccessibleBy (ctx : CollectPatternVars.Context) : Bool :=
  let i := ctx.paramDeclIdx
  match ctx.ctorVal? with
  | some ctorVal => i ≥ ctorVal.numParams
  | none =>
    if h : i < ctx.paramDecls.size then
      let d := ctx.paramDecls[i]
      d.2.isExplicit
    else
      false
theorem it_is_that : @isNextArgAccessible = @isNextArgAccessibleBy := rfl

def context (i n : Nat) : CollectPatternVars.Context :=
  { funId := ⟨.missing⟩, explicit := false, ellipsis := false, paramDecls := #[], paramDeclIdx := i, namedArgs := #[], args := []
    ctorVal? := some { name := `c, levelParams := [], type := .sort 0, induct := `I, cidx := 0, numParams := n, numFields := 1, isUnsafe := false } }
theorem it_says_otherwise : isNextArgAccessible (context (2 ^ 64) (2 ^ 64 + 1)) ≠ isNextArgAccessibleBy (context (2 ^ 64) (2 ^ 64 + 1)) := by native_decide
theorem boom : False := it_says_otherwise (by rw [it_is_that])
#print axioms boom

module
import all Lean.Elab.Do.Legacy
import all Init.Prelude
import all Init.Meta.Defs
import Lean
open Lean Elab Term Do ToTerm

/-! spec 023 FR93: an identifier of a quotation has with it what Lean's own quotation resolves it to. In the pattern `.pure a u`
that `matchNestedTermResult` makes for a nested `do` block, slean up to 1.12.0 left `Pure.pure` out: 13 resolved names in a
program, and 14 in a proof. Nothing is private here but what `import all` opens. -/

def ctx : Macro.Context :=
  { methods := default, quotContext := `M, currMacroScope := 7, ref := .missing, currRecDepth := 0, maxRecDepth := 100 }
/-- The identifiers in a syntax that a quotation resolved beforehand. -/
def count : Nat → Syntax → Nat
  | 0, _ => 0
  | _, .ident _ _ _ ps => ps.length
  | n + 1, .node _ _ as => (as.toList.map (count n)).sum
  | _, _ => 0
def found : Nat := match matchNestedTermResult .missing #[] true true false ctx default with
  | .ok l _ => (l.map (count 20)).sum
  | .error _ _ => 0
#eval found
/-- The definition, down to what the kernel computes: only `mkInfoFromRefPos` and its like stand between, unfolded here. -/
theorem slow : found = 14 := by
  unfold found matchNestedTermResult
  simp only [mkTuple, mkUnit, pure, bind, EStateM.pure, EStateM.bind, ReaderT.pure, ReaderT.bind, Functor.map, EStateM.map,
    MonadRef.mkInfoFromRefPos, getCurrMacroScope, MonadQuotation.getContext]
  decide +kernel
theorem fast : found = 13 := by native_decide
theorem no : False := by have := slow.symm.trans fast; contradiction
#print axioms no

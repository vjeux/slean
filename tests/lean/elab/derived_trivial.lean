import Lean
open Lean

/-!
spec 002 FR17: derived `BEq` and `Hashable` of one-field structures (compiled code holds the
field itself), and the derived instances whose hand ports phase 4b removed.
-/

#eval hash (⟨`x⟩ : FVarId)
#eval hash (⟨`x.y⟩ : MVarId)
#eval hash (⟨`u⟩ : LMVarId)
#eval (⟨`x⟩ : FVarId) == ⟨`x⟩
#eval (⟨`x⟩ : FVarId) == ⟨`y⟩
#eval (⟨`a⟩ : MVarId) == ⟨`a⟩
#eval (⟨`a⟩ : MVarId) == ⟨`b⟩
#eval (⟨3⟩ : InternalExceptionId) == ⟨3⟩
#eval (⟨3⟩ : InternalExceptionId) == ⟨4⟩
#eval hash (JsonNumber.mk 5 1)
#eval hash (JsonNumber.mk (-5) 2)
#eval (default : Json)
#eval (Lean.Elab.ComputeKind.regular == .meta, Lean.Elab.ComputeKind.meta == .meta)
#eval (Lean.Parser.LeadingIdentBehavior.default == .symbol, Lean.Parser.LeadingIdentBehavior.both == .both)

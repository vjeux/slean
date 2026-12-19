import Lean
open Lean Meta

/-! TryThis', Hint's and CoeAttr's hand-written instances, which the modules hold as globals
(spec 002 FR16), against Lean: the String/SuggestionText coercions, ToMessageData of suggestion
texts and suggestions, and ToExpr of the coercion function infos. -/

#eval show MetaM Unit from do
  let t : Tactic.TryThis.SuggestionText := "simp only [foo]"
  let s : Tactic.TryThis.Suggestion := t
  let h : Hint.Suggestion := t
  IO.println s!"{← (toMessageData t).toString} | {← (toMessageData s).toString} | {← (toMessageData h).toString}"
  IO.println s!"{s.preInfo?} {s.postInfo?} {h.span?.isNone} {h.previewSpan?.isNone}"
  let s2 : Tactic.TryThis.Suggestion := { s with messageData? := some m!"custom" }
  IO.println s!"{← (toMessageData s2).toString}"
  let i : CoeFnInfo := { numArgs := 3, coercee := 2, type := .coeFun }
  IO.println s!"{← ppExpr (toExpr i)} : {← ppExpr (toTypeExpr CoeFnInfo)}"
  for ty in [CoeFnType.coe, .coeFun, .coeSort] do
    IO.println s!"{← ppExpr (toExpr ty)} : {← ppExpr (toTypeExpr CoeFnType)}"

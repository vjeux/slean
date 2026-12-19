import Lean
/-!
spec 023 FR64: a ported module sets every global Lean's initializers set. Building a
`Lean.Parser.InputContext` without its `endPos_valid` field elaborates the field's auto parameter
(`by simp`), whose syntax `meta_initialize_Lean_Parser_Types` sets. slean's port of
`Lean.Parser.Types` once left it unset, and Mathlib's linters, which build `InputContext`s this
way, crashed slean (Mathlib.Tactic.Linter.Style, UnusedTactic, DocString, Batteries.Tactic.Trans).
-/
open Lean Parser

def ctx : InputContext :=
  { inputString := "abc", fileName := "<test>", fileMap := FileMap.ofString "abc" }

#eval ctx.inputString
#eval ctx.endPos

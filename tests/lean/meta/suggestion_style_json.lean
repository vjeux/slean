import Lean
open Lean Meta Tactic.TryThis
set_option linter.deprecated false

/-! `ToJson SuggestionStyle` (TryThis.lean: `SuggestionStyle := Json deriving ToJson`) through its
compiled lambda, against Lean: each predefined style and a value. -/

#eval (toJson SuggestionStyle.success).compress
#eval (toJson (SuggestionStyle.error)).compress
#eval (toJson (SuggestionStyle.warning (decorated := false))).compress
#eval (toJson SuggestionStyle.asHypothesis).compress
#eval (toJson (SuggestionStyle.value 0.5)).compress

import Lean
open Lean Meta Tactic.TryThis

/-! TryThis' SuggestionStyle presets, which the module holds as closed-term globals (spec 002 FR16),
against Lean. -/

set_option linter.deprecated false in
#eval IO.println s!"{(SuggestionStyle.success : Json).compress} {(SuggestionStyle.asHypothesis : Json).compress} {(SuggestionStyle.asInaccessible : Json).compress}"

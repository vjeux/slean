import Lean
open Lean Meta Tactic.TryThis

/-! TryThis' SuggestionStyle.error and SuggestionStyle.warning against Lean, decorated and not:
the JSON objects their `json%` literals build, compressed and pretty, with their field order. -/

set_option linter.deprecated false

#eval do
  for d in [true, false] do
    let e : Json := SuggestionStyle.error d
    let w : Json := SuggestionStyle.warning d
    IO.println e.compress
    IO.println w.compress
    IO.println e.pretty

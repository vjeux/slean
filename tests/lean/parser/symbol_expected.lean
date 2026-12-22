import Lean
open Lean Parser

/-!
spec 023 FR87: the symbol parsers' expected lists, made once per symbol, give the reference's
error messages: `symbol` (a missing closing parenthesis, `:=`, `with`), `nonReservedSymbol`
(`max` in a universe, `only`) and `unicodeSymbol`, whose one expected element lists both forms
(`expected '↦', '=>'`).
-/

def parse (cat : Name) (input : String) : CoreM Unit := do
  match runParserCategory (← getEnv) cat input with
  | .ok s => IO.println s!"ok: {s}"
  | .error e => IO.println s!"error: {e}"

-- `symbol`: a missing closing parenthesis, a missing `:=`, a missing `with`.
#eval parse `term "(1 + 2"
#eval parse `command "def f : Nat 1"
#eval parse `term "match x | _ => 1"
-- `nonReservedSymbol`: `max` and `imax` in universes, `at` and `only`.
#eval parse `level "max"
#eval parse `tactic "simp onl [h]"
-- `unicodeSymbol`: `fun x` without its arrow, `∀ x` without its comma, `×`.
#eval parse `term "fun x y"
#eval parse `term "∀ x y"
#eval parse `term "fun x => x ×"
-- Successes, the same symbols.
#eval parse `term "fun x ↦ (x, x)"
#eval parse `term "∀ x, x = x"

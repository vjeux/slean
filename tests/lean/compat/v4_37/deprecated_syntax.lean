/-!
spec 036 FR3: Lean v4.37.0 reports deprecated syntax where it is expanded or elaborated
(`Lean.Elab.DeprecatedSyntax`): `deprecated_syntax` with and without replacement alternatives,
`@[deprecated]` on `syntax`, and the warnings in terms, tactics, commands, `do` elements and
quotations, with the replacement hints.
-/

syntax (name := oldPlus) term:65 " +++ " term:66 : term
macro_rules | `($a +++ $b) => `($a + $b)

deprecated_syntax oldPlus "use `+` instead" (since := "2026-01-01")
  | `($a +++ $b) => `($a + $b)

example : 1 +++ 2 = 3 := rfl

def usesOldPlus (n : Nat) : Nat := n +++ 1

@[deprecated "use `1` instead" (since := "2026-01-01")]
syntax "oldOne" : term
macro_rules | `(oldOne) => `(1)

example : oldOne = 1 := rfl

syntax (name := oldTriv) "old_trivial" : tactic
macro_rules | `(tactic| old_trivial) => `(tactic| trivial)

deprecated_syntax oldTriv (since := "2026-01-01")
  | _ => `(tactic| trivial)

example : True := by old_trivial

example : True ∧ True := by
  constructor
  · old_trivial
  · old_trivial

syntax (name := oldCmd) "#old_cmd" : command
macro_rules | `(#old_cmd) => `(#check 1)

deprecated_syntax oldCmd "no longer needed"

#old_cmd

syntax (name := oldDo) "old_skip" : doElem
macro_rules | `(doElem| old_skip) => `(doElem| pure ())

deprecated_syntax oldDo "use `pure ()`" (since := "2026-01-01")

def doBlock : IO Unit := do
  old_skip
  IO.println "done"

-- A macro that produces deprecated syntax: the warning is not repeated inside the expansion.
macro "wrap_plus" : term => `(2 +++ 3)

example : wrap_plus = 5 := rfl

-- Quotations of deprecated syntax.
open Lean in
def quoted : MacroM (TSyntax `term) := `(1 +++ 2)

-- Rules for a deprecated kind do not report deprecated syntax in their right-hand sides.
macro_rules | `($a +++ $b) => `($a + $b + oldOne - 1)

example : 2 +++ 2 = 4 := rfl

-- `linter.deprecated` does not cover syntax; `linter.deprecated.syntax` does.
set_option linter.deprecated false in
example : 1 +++ 1 = 2 := rfl

set_option linter.deprecated.syntax false in
example : 1 +++ 1 = 2 := rfl

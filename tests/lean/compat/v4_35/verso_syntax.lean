import Lean

/-
spec 036 FR5 (Layer 2): Lean v4.35 Verso docstrings (`Lean.Doc.Syntax.*` syntax kinds
instead of v4.36's `Lean.Doc.Parser.*`).
-/

set_option doc.verso true

/-!
Module docstring in Verso mode referencing {name}`Nat`.
-/

/--
Declaration docstring referencing {name}`versoSample`.
-/
def versoSample : Nat := 7

/-- info: 7 -/
#guard_msgs in
#eval versoSample

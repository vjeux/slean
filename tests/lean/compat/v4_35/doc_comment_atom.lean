/-!
spec 036 FR5 (Layer 2): Lean v4.35 bare-Atom `commentBody` and `moduleDoc` syntax,
`getDocStringText`, and `#guard_msgs` docstring extraction.
-/

/-! Module doc string parsed as bare `Syntax.atom` in v4.35. -/

/-- A documented definition in v4.35. -/
def documentedVal : Nat := 42

/-- info: 42 -/
#guard_msgs in
#eval documentedVal

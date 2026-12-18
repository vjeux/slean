/-!
spec 036 FR3: Lean v4.37.0 reports more uses of deprecated constants: fields through field
notation and structure instances, leading-dot identifiers, parser names, configuration items, and
automation attributes on deprecated declarations (`Linter.checkDeprecatedAutomationAttr`).
-/

structure Pt where
  x : Nat
  y : Nat := 0
  newY : Nat := 0

attribute [deprecated Pt.newY (since := "2026-01-01")] Pt.y

def p : Pt := { x := 1 }

-- Field notation.
example : p.y = 0 := rfl

-- A structure instance field with a default value can be omitted, so it is reported.
example : Pt := { x := 1, y := 2 }

inductive Color where
  | red
  | newRed

attribute [deprecated Color.newRed (since := "2026-01-01")] Color.red

-- A leading-dot identifier.
example : Color := .red

def oldF (n : Nat) : Nat := n + 1
@[deprecated "unfold `oldF` instead" (since := "2026-01-01")]
theorem oldF_eq (n : Nat) : oldF n = n + 1 := rfl

-- An automation attribute on a deprecated declaration.
attribute [simp] oldF_eq

@[simp, deprecated "no replacement" (since := "2026-01-01")]
theorem oldG (n : Nat) : n + 0 = n := rfl

-- Uses of a deprecated declaration inside a deprecated declaration are not reported.
@[deprecated "no replacement" (since := "2026-01-01")]
theorem usesOld (n : Nat) : oldF n = n + 1 := oldF_eq n

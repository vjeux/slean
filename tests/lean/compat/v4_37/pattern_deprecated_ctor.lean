/-!
spec 036 FR5: `CollectPatternVars.collect` at Lean v4.37.0 (Lean/Elab/PatternVar.lean) resolves a
pattern's identifiers under `withoutCheckDeprecated` (`processId`, `processCtorAppCore`): a
deprecated constructor is reported once, when the pattern is elaborated, and a pattern variable
named like a deprecated constant is no use of it.
-/

inductive Shape where
  | dot
  | box (n : Nat)
  | point
  | square (n : Nat)

attribute [deprecated Shape.point (since := "2026-01-01")] Shape.dot
attribute [deprecated Shape.square (since := "2026-01-01")] Shape.box

def area : Shape → Nat
  | .dot => 0
  | Shape.box n => n * n
  | _ => 1

open Shape in
def area' : Shape → Nat
  | dot => 0
  | box n => n * n
  | _ => 1

@[deprecated "no replacement" (since := "2026-01-01")]
def total : Nat := 0

-- `total` is a pattern variable here, not the deprecated constant.
def idNat : Nat → Nat
  | total => total

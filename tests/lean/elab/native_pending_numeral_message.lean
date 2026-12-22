/-! spec 027 FR28: a numeral whose `OfNat` instance is still pending when the native elaborator
finishes keeps its extra message (`elabNumLit`'s `extraMsg`), which the failure to synthesize it
prints: "numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the
expected type is …" (tests/elab/4365.lean's `x ++ x`). An instance argument of an application has no
such message (`needsZero`). -/

example : String :=
  let x := 0
  x ++ x

example : String := 0 ++ 0
example (s : String) : String := s ++ 10
example : Nat → String := fun _ => "a" ++ (0 : _)
example (s : List Nat) : List Nat := s ++ 0

example (s : String) : Bool := s == 0
example (s : String) : Prop := s = 0
example (s : String) : Prop := s < 0
example (s : String) : String := id 0
example : String := 0

def needsZero {α : Type} [OfNat α 0] (a : α) : α := a

example : String := needsZero "a"
example : String := (needsZero 0 : _)
example (s : String) : String := s ++ needsZero 0

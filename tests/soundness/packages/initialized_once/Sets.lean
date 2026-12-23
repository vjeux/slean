import Lean
initialize flag : Bool ← pure true
initialize counter : IO.Ref Nat ← IO.mkRef 1

import Lean
open Lean
/-- What the first version hadn't. -/
def another : Nat := 2
initialize counted : IO.Ref Nat ← IO.mkRef 3
initialize marked : TagAttribute ← registerTagAttribute `marked "a mark"
register_option kept.depth : Nat := { defValue := 4 }
def version : Nat := another

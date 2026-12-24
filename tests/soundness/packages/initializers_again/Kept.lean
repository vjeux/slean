import Lean
open Lean
initialize counted : IO.Ref Nat ← IO.mkRef 3
initialize marked : TagAttribute ← registerTagAttribute `marked "a mark"
register_option kept.depth : Nat := { defValue := 4 }
def version : Nat := 1

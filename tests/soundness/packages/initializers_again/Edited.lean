import Lean
initialize number : Nat ← return 5
initialize twice : Nat ← return number + number
initialize kind : String ← return "text"
initialize turned : Nat ← return 6
initialize counted : IO.Ref Nat ← IO.mkRef 1
register_option edited.depth : Nat := { defValue := 4 }
initialize edited : Lean.TagAttribute ← Lean.registerTagAttribute `edited "a mark"
def next : Nat := number + 1

import Lean
def seven : Nat := 7
initialize number : Nat ← return seven
initialize twice : Nat ← return number + number
initialize kind : Nat ← return 8
def turned : Nat := 9
initialize counted : IO.Ref Nat ← IO.mkRef 100
register_option edited.depth : Nat := { defValue := 5 }
initialize edited : Lean.TagAttribute ← Lean.registerTagAttribute `edited "another mark"
initialize added : Nat ← return 10
def next : Nat := number + 1

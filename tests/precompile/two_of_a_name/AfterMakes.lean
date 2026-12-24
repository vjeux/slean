import Makes
/-! The compiler gave these names in the module that this file imports. -/
/-- cannot compile `Makes.r._redArg`: Lean's compiler made a function of that name for `Makes.r` in the module `Makes`. Rename this one. -/
#guard_msgs (error, substring := true) in
def Makes.r._redArg (n : Nat) : Nat := n + 100
/-- cannot compile `Makes.b._boxed`: Lean's compiler made a function of that name for `Makes.b` in the module `Makes`. Rename this one. -/
#guard_msgs (error, substring := true) in
def Makes.b._boxed (n : UInt8) : UInt8 := n + 100
/-- cannot compile `Makes.word._closed_0`: Lean's compiler made a function of that name for `Makes.word` in the module `Makes`. Rename this one. -/
#guard_msgs (error, substring := true) in
def Makes.word._closed_0 : String := "not zero"
theorem right : Makes.r 0 0 = 1 ∧ Makes.b 0 = 1 ∧ [0].map Makes.b = [1] ∧ Makes.word 0 = "zero" ∧
    Makes.all 0 = (1, 1, [7], "zero") := by native_decide

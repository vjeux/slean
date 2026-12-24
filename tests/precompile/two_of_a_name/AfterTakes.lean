import Takes
/-! A module that this file imports declares functions under the names of those that the compiler would make here. -/
/-- error: cannot compile `Makes.r`: Lean's compiler makes a function `Makes.r._redArg` for it, and the module `Takes` declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def Makes.r (n : Nat) (_unused : Nat) : Nat := n + 1
/-- error: cannot compile `Makes.b`: Lean's compiler makes a function `Makes.b._boxed` for it, and the module `Takes` declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def Makes.b (n : UInt8) : UInt8 := n + 1
/-- error: cannot compile `Makes.word`: Lean's compiler makes a function `Makes.word._closed_0` for it, and the module `Takes` declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def Makes.word (n : Nat) : String := if n = 0 then "zero" else "some"
theorem right : Makes.r._redArg 0 = 100 ∧ Makes.b._boxed 0 = 100 ∧ Takes.all 0 = (100, 100, 100, "not zero") := by
  native_decide

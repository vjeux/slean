import Lean
def foo : String := "abc"
def foo._unsafe_rec : Nat := 5
#eval foo.length
theorem after : 1 = 1 := rfl

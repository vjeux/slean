import Held

/-! The control: the library's code interpreted, as the option says, reads what the initializer made, with slean as with stock
Lean, and `five_in_the_library` is refused. -/
set_option interpreter.prefer_native false in
theorem nine_interpreted : hiddenPlus 0 = 9 := by native_decide
#print axioms nine_interpreted

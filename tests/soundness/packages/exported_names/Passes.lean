import Exported
/-! It calls the function that `Exported` exports, and has no extern. -/
@[noinline] def Passes.on (n : UInt32) : UInt32 := Exported.page n + 10

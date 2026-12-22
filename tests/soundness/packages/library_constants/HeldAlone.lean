/-! `Held`, in a library that nothing but Lean code is linked with. -/

initialize heldAlone : IO.Ref UInt32 ← IO.mkRef 5
def atLoadAlone : UInt32 := unsafe unsafeBaseIO heldAlone.get

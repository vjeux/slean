/-! Values that are not objects, which `lean` reads from the library's variables by their types. -/
initialize flag : Bool ← return true
initialize byte : UInt8 ← return 8
initialize half : UInt16 ← return 16
initialize letter : Char ← return 'A'
initialize word : UInt64 ← return 0x1122334455667788
initialize size : USize ← return 9
initialize real : Float ← return 1.5
initialize single : Float32 ← return 2.5
initialize start : IO.Ref UInt32 ← IO.mkRef 5
/-- Computed as the library is loaded: 5, whatever a file does to `start` before it reads it. -/
def atStart : UInt32 := unsafe unsafeBaseIO start.get
